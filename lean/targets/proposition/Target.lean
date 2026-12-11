import Mathlib

def wishpool_target_prop : Prop :=
  let phi : ℝ := (1 + Real.sqrt 5) / 2
  let digit (i : ℕ) : ℤ :=
    Int.floor ((4 : ℝ) ^ (i + 1) * phi) - 4 * Int.floor ((4 : ℝ) ^ i * phi)
  let valid (word : List Bool) : Prop :=
    ¬ ∃ u v : List Bool, word = u ++ [true, true] ++ v
  let value (word : List Bool) : ℕ :=
    (word.foldr
      (fun bit (acc : ℕ × ℕ) =>
        (acc.1 + 1, acc.2 + (if bit then Nat.fib acc.1 else 0)))
      (2, 0)).2
  ∀ (n : ℕ) (start : Fin n) (step : Fin n → Bool → Option (Fin n))
    (output : Fin n → Fin 4),
    let run (word : List Bool) : Option (Fin n) :=
      word.foldl (fun state bit => state.bind (fun q => step q bit)) (some start)
    step start false = some start →
    output start = 0 →
    (∀ word : List Bool, (∃ q : Fin n, run word = some q) ↔ valid word) →
    (∀ (i : ℕ) (word : List Bool), valid word → value word = 4 ^ i →
      ∃ q : Fin n, run word = some q ∧ ((output q).val : ℤ) = digit i) →
    22 ≤ n
