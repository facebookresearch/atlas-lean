# The submodule of forms of a given degree

Let $R$ be a commutative semiring with identity, $I$ any set of variables and $m$ a nonnegative integer. The **homogeneous submodule of degree $m$** in $R[X_i\mid i\in I]$ consists of the polynomials for which every monomial with nonzero coefficient has total degree $m$.

For a monomial $\prod_i X_i^{a_i}$, only finitely many of the nonnegative integer exponents $a_i$ are nonzero, and the total degree is $\sum_i a_i$. The zero polynomial belongs to every such submodule.

## Sources

- Mathlib: [MvPolynomial.homogeneousSubmodule](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/MvPolynomial/Homogeneous.lean#L87 "MvPolynomial.homogeneousSubmodule").
- Mathlib: [MvPolynomial.IsHomogeneous](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/MvPolynomial/Homogeneous.lean#L46 "MvPolynomial.IsHomogeneous") for the homogeneity condition.
