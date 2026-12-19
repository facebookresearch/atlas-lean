# Truncating multivariate power series on finite sets of monomials

Let $R$ be a commutative semiring with identity, $I$ any set of variables and $S$ a finite set of finitely supported exponent vectors $\alpha:I\to\mathbb N$, with no closure condition. The truncation $T_S$ is the $R$-linear map from formal power series over $R$ in these variables to polynomials that keeps the coefficients at the exponents in $S$: $T_S(f)=\sum_{\alpha\in S} f_\alpha X^\alpha$, where $f_\alpha$ is the coefficient of $X^\alpha$ in $f$.

## Idea

To compute selected coefficients of a formal series, it is enough to keep the corresponding monomials in a polynomial. Any finite selection works for this operation, and truncation behaves well under nesting and under a change of coefficients. To read a coefficient of a product or a power from truncations, the selections must be lower sets, closed under taking divisors, and contain the monomial being read.

## Statements

- [Keeping finitely many monomials of a formal series](keep-a-finite-set-of-monomials.md): the definition.
- [Which polynomials survive a truncation unchanged?](a-polynomial-fixed-by-truncation.md)
- [Truncating to a smaller set after a larger one](nested-truncations.md)
- [Truncation commutes with changing coefficients](changing-the-coefficient-semiring.md)
- [A product coefficient from two finite lower sets](a-product-coefficient-from-two-truncations.md)
- [A power computed with a final truncation](powers-after-truncation.md)

## Related results

- [Bij On aeval X add C of is Lower Set](../bij-on-aeval-x-add-c-of-is-lower-set.md)

## Sources

- Benjamin Sambale, [*An invitation to formal power series*](https://arxiv.org/pdf/2205.00879v7), arXiv:2205.00879v7 (1 August 2026), Definition 8.1(i)–(ii), p. 42, for the coefficient description of series and the finite support of polynomials over a field in finitely many variables. The linked articles give the pinned Mathlib results for truncation over commutative semirings.
