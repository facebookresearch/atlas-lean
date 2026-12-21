# Differentiating the coefficients of a polynomial

Let $A$ be a commutative ring with identity and let $D:A\to A$ be a derivation. The **coefficientwise derivation** on $A[X]$ is the $\mathbb Z$-linear derivation $f\mapsto f^D$ given by

$$
\left(\sum_{i=0}^n a_i X^i\right)^D = \sum_{i=0}^n D(a_i)X^i
\qquad (n\ge 0,\ a_i\in A).
$$

It sends $X$ to zero and a constant polynomial $a$ to the constant polynomial $D(a)$.

## Sources

- Pinned Mathlib: [Differential.mapCoeffs](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Derivation/MapCoeffs.lean#L105 "Differential.mapCoeffs"), [its coefficient formula](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Derivation/MapCoeffs.lean#L109 "Differential.coeff_mapCoeffs") and [values on the indeterminate and constants](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Derivation/MapCoeffs.lean#L118-L123).
