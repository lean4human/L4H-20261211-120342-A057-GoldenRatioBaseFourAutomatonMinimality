import Target

private noncomputable def Golden.phi : ℝ := (1 + Real.sqrt 5) / 2

private theorem Golden.phi_bounds : (8 : ℝ) / 5 < Golden.phi ∧ Golden.phi < 13 / 8 := by
  have hn := Real.sqrt_nonneg (5 : ℝ)
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)
  constructor <;> unfold Golden.phi
  · by_contra! h
    nlinarith [mul_nonneg (show 0 ≤ (11 : ℝ) / 5 - Real.sqrt 5 by linarith)
      (show 0 ≤ (11 : ℝ) / 5 + Real.sqrt 5 by linarith)]
  · by_contra! h
    nlinarith [mul_nonneg (show 0 ≤ Real.sqrt 5 - (9 : ℝ) / 4 by linarith)
      (show 0 ≤ Real.sqrt 5 + (9 : ℝ) / 4 by linarith)]

private theorem Golden.phi_sq : Golden.phi ^ 2 = Golden.phi + 1 := by
  unfold Golden.phi
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]

private structure Golden.StateData where
  lower : ℤ × ℤ
  upper : ℤ × ℤ
  digit : Fin 4
  onZero : Fin 21
  onOne : Option (Fin 21)

-- The endpoints represent a + b φ for the scaled error 4(companion − φ value).
-- State zero represents the error zero. Missing transitions reject a second one.
private def Golden.data (q : Fin 21) : Golden.StateData :=
  ([
    ⟨(0, 0), (0, 0), 0, 0, some 1⟩,
    ⟨(-2, 2), (0, 1), 2, 2, none⟩,
    ⟨(-1, 0), (-4, 2), 0, 3, some 4⟩,
    ⟨(-6, 4), (-1, 1), 3, 5, some 6⟩,
    ⟨(2, 0), (-1, 2), 1, 7, none⟩,
    ⟨(-2, 1), (-5, 3), 0, 8, some 9⟩,
    ⟨(1, 0), (-2, 2), 2, 10, none⟩,
    ⟨(-3, 1), (-6, 3), 1, 11, some 12⟩,
    ⟨(0, 0), (-3, 2), 3, 13, some 1⟩,
    ⟨(0, 1), (-3, 3), 2, 14, none⟩,
    ⟨(-4, 2), (-7, 4), 0, 15, some 16⟩,
    ⟨(-1, 1), (-4, 3), 3, 17, some 6⟩,
    ⟨(-1, 2), (-4, 4), 1, 18, none⟩,
    ⟨(-5, 3), (0, 0), 0, 8, some 1⟩,
    ⟨(-6, 3), (-1, 0), 1, 11, some 4⟩,
    ⟨(-3, 2), (-6, 4), 3, 5, some 1⟩,
    ⟨(-3, 3), (2, 0), 2, 7, none⟩,
    ⟨(-7, 4), (-2, 1), 0, 15, some 9⟩,
    ⟨(-8, 4), (-3, 1), 1, 19, some 12⟩,
    ⟨(-4, 3), (-12, 8), 3, 10, some 20⟩,
    ⟨(-12, 8), (1, 0), 3, 10, none⟩
   ] : List Golden.StateData).getD q.val ⟨(0, 0), (0, 0), 0, 0, none⟩

private def Golden.step (q : Fin 21) (bit : Bool) : Option (Fin 21) :=
  if bit then (Golden.data q).onOne else some (Golden.data q).onZero

private def Golden.previousOne (q : Fin 21) : Bool := (Golden.data q).onOne.isNone

private noncomputable def Golden.endpoint (z : ℤ × ℤ) : ℝ := (z.1 : ℝ) + (z.2 : ℝ) * Golden.phi

private def Golden.interval (q : Fin 21) (r : ℝ) : Prop :=
  if q = 0 then r = 0
  else Golden.endpoint (Golden.data q).lower < r ∧ r < Golden.endpoint (Golden.data q).upper

private noncomputable def Golden.updateError (b : Bool) (r : ℝ) : ℝ :=
  (1 - Golden.phi) * r + if b then 8 - 4 * Golden.phi else 0

private theorem Golden.transition {q q' : Fin 21} {b : Bool} {r : ℝ}
    (hstep : Golden.step q b = some q') (hr : Golden.interval q r) :
    Golden.interval q' (Golden.updateError b r) := by
  obtain ⟨hl, hu⟩ := Golden.phi_bounds
  have hsq := Golden.phi_sq
  have hneg : 1 - Golden.phi < 0 := by linarith
  fin_cases q <;> cases b <;> simp [Golden.step, Golden.data] at hstep
  all_goals subst q'
  all_goals norm_num [Golden.interval, Golden.data, Golden.endpoint, Golden.updateError] at hr ⊢
  all_goals first
    | (rw [hr]; constructor <;> linarith)
    | simp [hr]
    | (obtain ⟨hleft, hright⟩ := hr
       have hl' := mul_lt_mul_of_neg_left hleft hneg
       have hr' := mul_lt_mul_of_neg_left hright hneg
       constructor <;> nlinarith only [hl', hr', hl, hu, hsq])

private def Golden.runFrom (q : Option (Fin 21)) (w : List Bool) : Option (Fin 21) :=
  w.foldl (fun state bit => state.bind fun p => Golden.step p bit) q

private theorem Golden.run_none (w : List Bool) : Golden.runFrom none w = none := by
  induction w with
  | nil => rfl
  | cons b w ih => exact ih

private theorem Golden.step_none (q : Fin 21) (b : Bool) :
    Golden.step q b = none ↔ Golden.previousOne q = true ∧ b = true := by
  fin_cases q <;> cases b <;> decide

private theorem Golden.step_previous {q q' : Fin 21} {b : Bool}
    (h : Golden.step q b = some q') : Golden.previousOne q' = b := by
  fin_cases q <;> cases b <;> simp [Golden.step, Golden.data] at h
  all_goals subst q'
  all_goals decide

private theorem Golden.valid_run (q : Fin 21) (w : List Bool) :
    (∃ p, Golden.runFrom (some q) w = some p) ↔
      ¬ ([true, true] <:+: w) ∧ (Golden.previousOne q = true → ¬ ([true] <+: w)) := by
  induction w generalizing q with
  | nil => simp [Golden.runFrom]
  | cons b w ih =>
    change (∃ p, Golden.runFrom (Golden.step q b) w = some p) ↔ _
    cases hs : Golden.step q b with
    | none =>
      obtain ⟨hp, rfl⟩ := (Golden.step_none q b).mp hs
      simp [Golden.run_none, hp]
    | some p =>
      have hp := Golden.step_previous hs
      have hn : ¬ (Golden.previousOne q = true ∧ b = true) :=
        fun h => by simpa [hs] using (Golden.step_none q b).mpr h
      rw [ih p, hp, List.infix_cons_iff]
      cases b <;> simp_all [not_or, and_comm]

private def Golden.weight (k : ℕ) : List Bool → ℕ
  | [] => 0
  | b :: w => (if b then Nat.fib (k + w.length) else 0) + Golden.weight k w

private theorem Golden.fold_weight (k : ℕ) (w : List Bool) :
    w.foldr (fun b (acc : ℕ × ℕ) =>
      (acc.1 + 1, acc.2 + (if b then Nat.fib acc.1 else 0))) (k, 0) =
      (k + w.length, Golden.weight k w) := by
  induction w with
  | nil => simp [Golden.weight]
  | cons b w ih => simp [Golden.weight, ih, Nat.add_comm, Nat.add_assoc]

private theorem Golden.weight_append (k : ℕ) (w : List Bool) (b : Bool) :
    Golden.weight k (w ++ [b]) = Golden.weight (k + 1) w + (if b then Nat.fib k else 0) := by
  induction w with
  | nil => simp [Golden.weight]
  | cons a w ih =>
    simp only [List.cons_append, Golden.weight, ih, List.length_append, List.length_singleton]
    rw [show k + (w.length + 1) = k + 1 + w.length by omega, ← Nat.add_assoc]

private theorem Golden.weight_two (k : ℕ) (w : List Bool) :
    Golden.weight (k + 2) w = Golden.weight k w + Golden.weight (k + 1) w := by
  induction w with
  | nil => simp [Golden.weight]
  | cons b w ih =>
    rw [Golden.weight, Golden.weight, Golden.weight, ih]
    rw [show k + 2 + w.length = (k + w.length) + 2 by omega,
        show k + 1 + w.length = (k + w.length) + 1 by omega, Nat.fib_add_two]
    cases b <;> simp [add_assoc, add_left_comm]

private noncomputable def Golden.error (w : List Bool) : ℝ :=
  4 * ((Golden.weight 3 w : ℝ) - Golden.phi * (Golden.weight 2 w : ℝ))

private theorem Golden.error_append (w : List Bool) (b : Bool) :
    Golden.error (w ++ [b]) = Golden.updateError b (Golden.error w) := by
  have h2 := Golden.weight_append 2 w b
  have h3 := Golden.weight_append 3 w b
  have h4 : Golden.weight 4 w = Golden.weight 2 w + Golden.weight 3 w :=
    Golden.weight_two 2 w
  have hmul := congrArg (fun t : ℝ => t * (Golden.weight 2 w : ℝ)) Golden.phi_sq
  unfold Golden.error Golden.updateError
  rw [h2, h3, h4]
  cases b <;> norm_num <;> nlinarith only [hmul]

private theorem Golden.run_interval (w : List Bool) (q : Fin 21)
    (h : Golden.runFrom (some 0) w = some q) : Golden.interval q (Golden.error w) := by
  induction w using List.reverseRecOn generalizing q with
  | nil =>
    have hq : q = 0 := by simpa [Golden.runFrom] using h.symm
    subst q
    simp [Golden.interval, Golden.error, Golden.weight]
  | append_singleton w b ih =>
    have hs : (Golden.runFrom (some 0) w).bind (fun p => Golden.step p b) = some q := by
      simpa [Golden.runFrom, List.foldl_append] using h
    cases hrun : Golden.runFrom (some 0) w with
    | none => simp [hrun] at hs
    | some p =>
      rw [Golden.error_append]
      exact Golden.transition (by simpa [hrun] using hs) (ih p hrun)

private theorem Golden.output_correct (q : Fin 21) (r : ℝ)
    (h : Golden.interval q r) :
    ((Golden.data q).digit.val : ℤ) = ⌊-r⌋ - 4 * ⌊-r / 4⌋ := by
  obtain ⟨hl, hu⟩ := Golden.phi_bounds
  have floors (a b : ℤ) (ha : (a : ℝ) ≤ -r) (ha' : -r < (a : ℝ) + 1)
      (hb : (b : ℝ) ≤ -r / 4) (hb' : -r / 4 < (b : ℝ) + 1) :
      ⌊-r⌋ = a ∧ ⌊-r / 4⌋ = b := ⟨Int.floor_eq_iff.mpr ⟨ha, ha'⟩,
        Int.floor_eq_iff.mpr ⟨hb, hb'⟩⟩
  fin_cases q
  all_goals norm_num [Golden.interval, Golden.data, Golden.endpoint] at h ⊢
  all_goals first
    | simp [h]
    | (obtain ⟨hleft, hright⟩ := h
       first
       | have hf := floors 1 0 (by norm_num; linarith) (by norm_num; linarith)
           (by norm_num; linarith) (by norm_num; linarith)
         rw [hf.1, hf.2]; decide
       | have hf := floors 0 0 (by norm_num; linarith) (by norm_num; linarith)
           (by norm_num; linarith) (by norm_num; linarith)
         rw [hf.1, hf.2]; decide
       | have hf := floors (-1) (-1) (by norm_num; linarith) (by norm_num; linarith)
           (by norm_num; linarith) (by norm_num; linarith)
         rw [hf.1, hf.2]; decide
       | have hf := floors (-2) (-1) (by norm_num; linarith) (by norm_num; linarith)
           (by norm_num; linarith) (by norm_num; linarith)
         rw [hf.1, hf.2]; decide
       | have hf := floors (-3) (-1) (by norm_num; linarith) (by norm_num; linarith)
           (by norm_num; linarith) (by norm_num; linarith)
         rw [hf.1, hf.2]; decide)

private theorem Golden.remove_companion (v u : ℕ) :
    let r := 4 * ((u : ℝ) - Golden.phi * (v : ℝ))
    ⌊-r⌋ - 4 * ⌊-r / 4⌋ = ⌊4 * (v : ℝ) * Golden.phi⌋ - 4 * ⌊(v : ℝ) * Golden.phi⌋ := by
  dsimp
  have h₁ : -(4 * ((u : ℝ) - Golden.phi * (v : ℝ))) =
      4 * (v : ℝ) * Golden.phi + (((-4 : ℤ) * (u : ℤ)) : ℝ) := by push_cast; ring
  have h₂ : -(4 * ((u : ℝ) - Golden.phi * (v : ℝ))) / 4 =
      (v : ℝ) * Golden.phi + ((-(u : ℤ)) : ℝ) := by push_cast; ring
  have f₁ : ⌊-(4 * ((u : ℝ) - Golden.phi * (v : ℝ)))⌋ =
      ⌊4 * (v : ℝ) * Golden.phi⌋ + (-4 : ℤ) * (u : ℤ) := by
    rw [h₁]
    simpa only [Int.cast_mul, Int.cast_neg] using
      Int.floor_add_intCast (4 * (v : ℝ) * Golden.phi) ((-4 : ℤ) * (u : ℤ))
  have f₂ : ⌊-(4 * ((u : ℝ) - Golden.phi * (v : ℝ))) / 4⌋ =
      ⌊(v : ℝ) * Golden.phi⌋ - (u : ℤ) := by
    rw [h₂, sub_eq_add_neg]
    simpa only [Int.cast_neg] using
      Int.floor_add_intCast ((v : ℝ) * Golden.phi) (-(u : ℤ))
  rw [f₂, f₁]
  ring

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  unfold wishpool_target_prop at h
  dsimp only at h
  have hvalid (w : List Bool) :
      (∃ q, Golden.runFrom (some 0) w = some q) ↔
        ¬ ∃ u v, w = u ++ [true, true] ++ v := by
    have he : ([true, true] <:+: w) ↔ ∃ u v, w = u ++ [true, true] ++ v := by
      constructor
      · rintro ⟨u, v, hv⟩
        exact ⟨u, v, hv.symm⟩
      · rintro ⟨u, v, hv⟩
        exact ⟨u, v, hv.symm⟩
    rw [Golden.valid_run, he]
    simp [Golden.previousOne, Golden.data]
  have hdigit (i : ℕ) (w : List Bool) (hw : ¬ ∃ u v, w = u ++ [true, true] ++ v)
      (hv : Golden.weight 2 w = 4 ^ i) :
      ∃ q, Golden.runFrom (some 0) w = some q ∧
        ((Golden.data q).digit.val : ℤ) =
          ⌊(4 : ℝ) ^ (i + 1) * Golden.phi⌋ - 4 * ⌊(4 : ℝ) ^ i * Golden.phi⌋ := by
    obtain ⟨q, hrun⟩ := (hvalid w).mpr hw
    refine ⟨q, hrun, ?_⟩
    rw [Golden.output_correct q _ (Golden.run_interval w q hrun)]
    unfold Golden.error
    rw [Golden.remove_companion, hv]
    push_cast
    rw [pow_succ, mul_comm (4 : ℝ) ((4 : ℝ) ^ i)]
  have hn := h 21 0 Golden.step (fun q => (Golden.data q).digit) (by decide)
    (by decide) hvalid (by
      intro i w hw hv
      rw [Golden.fold_weight] at hv
      exact hdigit i w hw hv)
  omega
