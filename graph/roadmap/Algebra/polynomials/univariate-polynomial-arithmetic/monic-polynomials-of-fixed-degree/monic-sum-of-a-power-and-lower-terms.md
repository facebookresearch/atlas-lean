# A power of the variable plus lower-degree terms is monic

Let $R$ be a semiring with identity, $n$ a nonnegative integer and $g\in R[X]$ a polynomial with $\deg g<n$, taking $\deg 0=\bot$ below every nonnegative integer. Then $X^n+g$ is monic: its leading coefficient is $1_R$.

## Sources

- Mathlib, [`Polynomial.monic_X_pow_add`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Polynomial/Monic.lean#L74-L77), with the definitions of [degree and monicity](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Polynomial/Degree/Defs.lean#L44-L60).
