# The point-indicator polynomial on a finite grid

Given a finite commutative ring $K$ with identity, a finite index set $I$ and a tuple $a\in K^I$, put $q=|K|$. The **point-indicator polynomial** associated to $a$ is

$$D_a=\prod_{i\in I}\bigl(1-(X_i-a_i)^{q-1}\bigr)\in K[X_i\mid i\in I].$$

With no coordinates, this is the empty product $1$. The displayed expression defines a polynomial even when $K$ is not a field; the name alone asserts no value away from $a$.

## Sources

- Sudhir R. Ghorpade, [*A Note on Nullstellensatz over Finite Fields*](https://arxiv.org/pdf/1806.09489v2), arXiv:1806.09489v2 (2018), §2.3, proof of Theorem 2.3(ii), p. 4, the product defining the common-zero indicator, specialized to the equations $X_i-a_i=0$ over the finite field. The pinned polynomial is defined over a finite commutative ring.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [MvPolynomial.indicator](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/FieldTheory/Finite/Polynomial.lean#L62 "MvPolynomial.indicator").
