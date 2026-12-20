# The punctured unit disc is not biholomorphic to the annulus of radii one and two

Let $D^*=\{z\in\mathbb C:0<|z|<1\}$ and $A=\{w\in\mathbb C:1<|w|<2\}$. There is no biholomorphism from $D^*$ onto $A$.

## Depends on

- [Open unit disc](../riemann-mapping-theorem/unit-disk.md): $D^*$ is obtained by deleting the center; the inner boundary of $A$ is instead a circle of positive radius.
- [Biholomorphic maps between open sets of the plane](../riemann-mapping-theorem/is-biholomorphic-on.md): a biholomorphism would be a holomorphic bijection with a holomorphic inverse.

## Proof depends on

- [Riemann's theorem on removable singularities: a function holomorphic on an open set except at one point, and bounded there, extends holomorphically across that point](../../cauchy-theory/isolated-singularities-laurent-series-and-residues/isolated-singularities/riemann-removable-singularity.md): suppose $f:D^*\to A$ were a biholomorphism. Since $|f|<2$, it extends to a holomorphic $F$ on the entire unit disc $D$. Continuity gives $1\le |F(0)|\le2$, so $F(D)$ lies in the closed annulus.
- [Open mapping theorem for Riemann surfaces](../../../../Geometry/differential-geometry/differentiable-manifolds/complex-geometry/identity-and-open-mapping-theorems-for-holomorph/holomorphic-open-mapping-one-dim.md): $F$ is nonconstant on the connected disc because it agrees there off zero with the bijection $f$. Its image is open. No open subset of the closed annulus can contain a point on either boundary circle, so $F(0)\in A$. Now let $g:A\to D^*$ be the inverse of $f$. For $z\in D^*$ we have $g(F(z))=z$. Continuity at $F(0)$ then gives $g(F(0))=0$, which is impossible since $g$ takes values in $D^*$.

## Related topics

- [Riemann mapping theorem](../riemann-mapping-theorem/riemann-mapping-normalized.md): it gives the unit disc as a conformal model for proper simply connected plane domains. It does not provide a single model for all plane domains with one hole.

## Sources

- Jiří Lebl, [*Guide to Cultivating Complex Analysis: Working the Complex Field*](https://www.jirka.org/ca/ca.pdf#page=159), v1.10 (November 5, 2026), §6.3. The non-equivalence is posed as an exercise in Exercise 6.3.6, printed p. 159. Definition 4.4.1, pp. 103–104, specifies both domains. The proof above uses the removable singularity theorem (Theorem 5.2.2, p. 125) and the open mapping theorem (Theorem 5.5.1, pp. 144–145).
