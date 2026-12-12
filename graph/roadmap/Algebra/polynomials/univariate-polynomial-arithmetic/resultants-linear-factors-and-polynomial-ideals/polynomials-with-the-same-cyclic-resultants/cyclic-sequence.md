# The cyclic resultant sequence of a polynomial

For a nonzero polynomial $f\in\mathbb C[X]$ and a positive integer $m$, its $m$-th **cyclic resultant** is

$$r_m(f)=\operatorname{Res}(f,X^m-1).$$

The polynomial $f$ is the first argument. The sequence records this value for each $m=1,2,\ldots$; comparing two such sequences means comparing their terms at the same index, with neither an absolute value nor a reordering.

## Depends on

- [Polynomials in one variable over a semiring](../../polynomial-ring.md)

## Proof depends on

None; this is a definition.

## Expansion

Specialize the ordinary resultant with the second polynomial fixed to $X^m-1$ as in Hillar, §1, p. 1, for the positive indices of §3, p. 10.

## Related results

- [Resultant as a Sylvester determinant](https://github.com/facebookresearch/atlas-lean/blob/fb5cd82b1e7562c5fc6af61cfa2b13f9286db6ea/graph/roadmap/Algebra/polynomials/univariate-polynomial-arithmetic/resultants-linear-factors-and-polynomial-ideals/resultant-as-a-sylvester-determinant.md)
- [Monic rational polynomials determined by resultant magnitudes](../monic-polynomials-determined-by-resultant-magnit/eq-of-forall-abs-resultant-x-pow-add-c-l.md)

## Sources

- Christopher J. Hillar, [*Cyclic Resultants*](https://arxiv.org/pdf/math/0401220v3), J. Symbolic Comput. 39 (2005), 653–669; arXiv:math/0401220v3, §1, p. 1, definition before Theorem 1.1, and §3, (3.1)–(3.3), p. 10.
