# Polynomials with the same cyclic resultants

Compare two complex polynomials by taking their resultants against $X^m-1$ for every positive integer $m$. If neither polynomial has a root of unity among its zeros, equal sequences can still come from different polynomials. Hillar describes the ambiguity by reversing one factor, with a parity condition that accounts for zero roots. For reciprocal polynomials the ambiguity disappears.

## The sequence and its computation

- [The cyclic resultant sequence of a polynomial](cyclic-sequence.md)
- [Reading cyclic resultants from the roots](root-product.md)
- [A determinant of a companion-matrix power computes a cyclic resultant](companion-determinant.md)
- [How a zero root changes every cyclic resultant](zero-roots.md)

## Equality of sequences

- [Matching nonzero roots when cyclic resultants agree](matching-roots.md)
- [The factor reversal describing equality of cyclic resultants](factor-description.md)
- [Cyclic resultants determine a reciprocal polynomial](reciprocal-uniqueness.md)

## Related results

- [Evaluation at the roots of a split polynomial computes the resultant](https://github.com/facebookresearch/atlas-lean/blob/fb5cd82b1e7562c5fc6af61cfa2b13f9286db6ea/graph/roadmap/Algebra/polynomials/univariate-polynomial-arithmetic/resultants-linear-factors-and-polynomial-ideals/resultant-as-a-product-of-evaluations.md) is the general root-product formula used in computing individual terms.
- [Reversing the coefficients of a polynomial](https://github.com/facebookresearch/atlas-lean/blob/c7fa5a11d4c34625bbbbfd0a03c5458f5d6c2782/graph/roadmap/Algebra/polynomials/univariate-polynomial-arithmetic/reversal-and-reciprocal-polynomials/coefficient-reversal.md) is ordinary reversal, without conjugation.
- [Monic rational polynomials determined by resultant magnitudes](../monic-polynomials-determined-by-resultant-magnit/eq-of-forall-abs-resultant-x-pow-add-c-l.md) uses inequalities for absolute resultants against $X^n+c$ over an unbounded set of shifts, rather than equality at the one shift $-1$.

## Sources

- Christopher J. Hillar, [*Cyclic Resultants*](https://arxiv.org/pdf/math/0401220v3), J. Symbolic Comput. 39 (2005), 653–669; arXiv:math/0401220v3, §1, Theorem 1.1, p. 1, reciprocal convention, p. 2, and Corollary 1.12, p. 4; §3, (3.1)–(3.2), pp. 9–10; §4, computation after (4.1) and proof of Theorem 1.1, pp. 12–13.
