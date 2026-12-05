# Compact operators between topological vector spaces

Let $E$ be a topological space with a distinguished zero and let $F$ be a topological
space. A function $T:E\to F$ satisfies the compact-operator predicate if there is a compact
subset $K\subseteq F$ such that $T^{-1}(K)$ is a neighborhood of $0$. The definition itself
does not require linearity or continuity. For bounded linear operators between complex
Banach spaces this says that the image of the closed unit ball has compact closure.

## Sources

- Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [definition of the compact-operator predicate](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Normed/Operator/Compact/Basic.lean#L61-L71 "IsCompactOperator") and [closed-ball characterization](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Normed/Operator/Compact/Basic.lean#L191-L195 "isCompactOperator_iff_isCompact_closure_image_closedBall").
- Tosio Kato, *Perturbation Theory for Linear Operators*, 1995 reprint, [source edition](https://webhomes.maths.ed.ac.uk/~v1ranick/papers/kato1.pdf), III §4.1, pp. 157–158 (compact operators between Banach spaces).
