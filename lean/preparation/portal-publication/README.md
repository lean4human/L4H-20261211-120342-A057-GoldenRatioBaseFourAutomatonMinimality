# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Minimality of the base-four golden-ratio automaton

## Original statement

    Let $\varphi=(1+\sqrt{5})/2$. For $i\ge 0$, number the base-four digits to the right of the radix point starting at zero. The digit of index $i$ is
    $$D_4(i)=\lfloor 4^{i+1}\varphi\rfloor-4\lfloor 4^i\varphi\rfloor.$$
    The authors report a Walnut automaton with 22 states for this digit task. Determine whether it is minimal under the conventions below. Equivalently, does every deterministic finite automaton with output satisfying these conventions and returning $D_4(i)$ on the Zeckendorf representations of $4^i$ for every $i\ge 0$ have at least 22 states?

## Source or original work

    Aaron Barnoff, Curtis Bright, and Jeffrey Shallit, 2024 preprint on finite automata for digits of the golden ratio and other quadratic irrationals. Section Five poses the question and gives the two conventions. The last paragraph of subsection Three reports the unresolved base-four case.

## Definitions and assumptions

    Read binary words most significant bit first. For $w=a_1\cdots a_t$, its Fibonacci value is
    $$\operatorname{val}(w)=\sum_{j=1}^{t} a_jF_{t+2-j},\qquad F_0=0,\quad F_1=1,\quad F_{k+2}=F_{k+1}+F_k.$$
    The machine has a finite state set, a start state and one output in $\{0,1,2,3\}$ per state. Its run is defined exactly on binary words without the substring $11$. A forbidden transition goes to the implicit rejecting state, which is excluded from the state count. A zero at the start state is a self-loop, and the start state has output zero, as in the paper's comparison. For every $i\ge 0$ and every legal word of value $4^i$, read the entire word and use the final state's output. The outputs on other positive values are unrestricted.
