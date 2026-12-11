# Individual degree bounds for a point-indicator polynomial

Let $K$ be a finite commutative ring with identity, let $q=|K|$, and let $a\in K^I$ for a finite set $I$. In the polynomial $D_a=\prod_{i\in I}(1-(X_i-a_i)^{q-1})$, the exponent of each variable in any monomial with nonzero coefficient is at most $q-1$.

Equivalently, the multiset that records the largest exponent of each variable is bounded by the multiset containing $q-1$ copies of each index. For the zero polynomial the former multiset is empty.

## Sources

- Sudhir R. Ghorpade, [*A Note on Nullstellensatz over Finite Fields*](https://arxiv.org/pdf/1806.09489v2), arXiv:1806.09489v2 (2018), §2.3, proof of Theorem 2.3(ii), p. 4, for the displayed product in the finite-field case with coordinate differences. The degree bound for the indicator over a finite commutative ring is the pinned assertion.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [MvPolynomial.degrees_indicator](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/FieldTheory/Finite/Polynomial.lean#L75 "MvPolynomial.degrees_indicator").
