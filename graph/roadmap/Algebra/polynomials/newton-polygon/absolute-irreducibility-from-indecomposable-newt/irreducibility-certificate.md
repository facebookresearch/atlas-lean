# An indecomposable Newton polygon certifies absolute irreducibility

Let $K$ be a field and let $f\in K[X,Y]$ be nonconstant. Assume that neither $X$ nor $Y$ divides $f$. If the convex hull of the exponent vectors of its nonzero terms is integrally indecomposable, then $f$ is irreducible in $\overline K[X,Y]$ for an algebraic closure $\overline K$ of $K$.

This is a sufficient test. Finding a decomposition of the polygon does not by itself exhibit a polynomial factor or certify that $f$ is reducible.

## Depends on

- [Field](../../../rings-and-fields/field.md)
- [Every field has an algebraic closure](../../../../FieldTheory/extensions-and-closure/algebraic-closure-existence.md)
- [Newton polygon](../newton-polygon.md)
- [Newton support](../newton-support.md)
- [Integral Minkowski decompositions](integral-decomposition.md)

## Proof depends on

- [Ostrowski's theorem in the plane](../newton-polygon-mul.md)
- [Membership in the Newton support](../mem-newton-support.md)
- [The Newton support lies in the Newton polygon](../newton-support-subset-newton-polygon.md)
- [Lattice polytopes](../../../../Combinatorics/polytopes-simplicial-complexes/ehrhart-polynomials-with-roots-on-the-canonical/lattice-polytope.md)
- [Every field has an algebraic closure](../../../../FieldTheory/extensions-and-closure/algebraic-closure-existence.md), for extending the coefficients to an algebraically closed field.

## Expansion

Pass to the algebraic closure; the field embedding preserves exactly the nonzero coefficients. For a factorization there, apply the product formula for Newton polygons. Indecomposability forces one factor’s polygon to be a single point, so that factor is a scalar times a monomial. A nonconstant monomial factor would make $X$ or $Y$ divide $f$. The support comparison under the coefficient embedding and this monomial-divisibility step are needed.

## Sources

- Planar case of Gao’s sufficient irreducibility criterion recalled in S. Gao and A. G. B. Lauder, [*Decomposition of Polytopes and Polynomials*](https://arxiv.org/pdf/math/0012099v1), arXiv:math/0012099v1 (12 December 2000), §2.1, Corollary 2 and its preceding argument, pp. 4–5. Published in *Discrete & Computational Geometry* 26 (2001), 89–104.
