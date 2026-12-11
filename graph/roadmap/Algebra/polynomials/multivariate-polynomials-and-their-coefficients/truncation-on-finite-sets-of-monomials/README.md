# Truncating multivariate power series on finite sets of monomials

To compute selected coefficients of a formal series, retain only the corresponding monomials in a polynomial. Any finite selection works for this operation. For a coefficient of a product, the two selections below are closed under taking divisors and both contain the monomial being read.

## Selecting coefficients

- [Keeping finitely many monomials of a formal series](keep-a-finite-set-of-monomials.md)
- [Which polynomials survive a truncation unchanged?](a-polynomial-fixed-by-truncation.md)
- [Truncating to a smaller set after a larger one](nested-truncations.md)
- [Truncation commutes with changing coefficients](changing-the-coefficient-semiring.md)

## Products and powers

- [A product coefficient from two finite lower sets](a-product-coefficient-from-two-truncations.md)
- [A power computed with a final truncation](powers-after-truncation.md)

## Related results

- [Bij On aeval X add C of is Lower Set](../bij-on-aeval-x-add-c-of-is-lower-set.md)
- [Truncating a first partial derivative](https://github.com/facebookresearch/atlas-lean/blob/c0e08ebc9eaa96bfb19756a043b127e3903606ae/graph/roadmap/RingTheory/formal-power-series/partial-derivatives-of-multivariate-power-series/truncation-before-differentiation.md)
- [Projection onto a single weighted component](https://github.com/facebookresearch/atlas-lean/blob/ad7b1349f1cf9a52bd2739639f820dfbba3fa49a/graph/roadmap/Algebra/polynomials/multivariate-polynomials-and-their-coefficients/weighted-homogeneous-components/component-projection.md)

## Sources

- Benjamin Sambale, [*An invitation to formal power series*](https://arxiv.org/pdf/2205.00879v7), arXiv:2205.00879v7 (1 August 2026), Definition 8.1(i)–(ii), p. 42, for the coefficient description of series and the finite support of polynomials over a field in finitely many variables. The linked articles give the pinned Mathlib results for truncation over commutative semirings.
