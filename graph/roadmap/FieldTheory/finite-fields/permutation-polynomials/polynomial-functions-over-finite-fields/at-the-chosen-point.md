# An indicator polynomial takes value one at its chosen point

Let $K$ be a finite commutative ring with identity, let $I$ be finite and choose $a\in K^I$. For the polynomial $D_a=\prod_{i\in I}(1-(X_i-a_i)^{|K|-1})$, one has $D_a(a)=1_K$.

The equality is in $K$, including the one-element ring where $1_K=0_K$.

## Sources

- Sudhir R. Ghorpade, [*A Note on Nullstellensatz over Finite Fields*](https://arxiv.org/pdf/1806.09489v2), arXiv:1806.09489v2 (2018), §2.3, proof of Theorem 2.3(ii), p. 4, for the value on the common zero set over a finite field. The equality on the diagonal holds at the pin without the field hypothesis.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [MvPolynomial.eval_indicator_apply_eq_one](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/FieldTheory/Finite/Polynomial.lean#L69 "MvPolynomial.eval_indicator_apply_eq_one").
