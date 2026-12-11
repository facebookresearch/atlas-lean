# An indicator polynomial vanishes at the other field points

Let $F$ be a finite field of order $q$ and $I$ a finite set. For $a,b\in F^I$ with $a\ne b$, the value at $a$ of the polynomial attached to $b$ satisfies

$$\left.\prod_{i\in I}\bigl(1-(X_i-b_i)^{q-1}\bigr)\right|_{X=a}=0.$$

The inequality is between the two tuples; it does not say that they differ at every coordinate.

## Sources

- Sudhir R. Ghorpade, [*A Note on Nullstellensatz over Finite Fields*](https://arxiv.org/pdf/1806.09489v2), arXiv:1806.09489v2 (2018), §2.3, proof of Theorem 2.3(ii), p. 4, for the value outside the common zero set of the defining equations, here the coordinate differences.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [MvPolynomial.eval_indicator_apply_eq_zero](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/FieldTheory/Finite/Polynomial.lean#L105 "MvPolynomial.eval_indicator_apply_eq_zero").
