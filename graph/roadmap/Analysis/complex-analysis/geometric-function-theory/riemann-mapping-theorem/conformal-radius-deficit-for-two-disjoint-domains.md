# Conformal-radius deficit for two disjoint plane domains

Let $U,V\subset\mathbb C$ be disjoint simply connected domains with $a\in U$, $b\in V$. For a domain $U$ marked at $a$, write $r_U(a)=|f'(0)|$ for the conformal radius, where $f$ maps the unit disc biholomorphically onto $U$ with $f(0)=a$. Then

$$
 r_U(a)\,r_V(b)\le |a-b|^2.
$$

Equality holds exactly when $U,V$ are the complementary open half-planes bounded by the perpendicular bisector of $[a,b]$, containing their respective marked points. No boundary regularity of either domain is assumed.

Here is an exact deficit identity. Let $M(z)=(z-a)/(z-b)$ on the Riemann sphere, $D=M(U)$, $E=M(V)$ (so $\infty\in E$), and $K=\widehat{\mathbb C}\setminus E$. Let $F$ be a conformal map from the unit disc onto $D$ taking $0$ to $0$, and $G$ one from the exterior unit disc, including infinity, onto $E$ taking infinity to infinity. Write their expansions as

$$
 F(z)=\sum_{j\ge1}a_jz^j,\qquad G(z)=c z+c_0+\sum_{j\ge1}b_jz^{-j}.
$$

Then $r=|a_1|=r_U(a)/|a-b|$, $C=|c|=|a-b|/r_V(b)$, and, for ordinary planar area,

$$
 C^2-r^2=\sum_{j\ge2}j|a_j|^2+\sum_{j\ge1}j|b_j|^2+\frac{\operatorname{area}(K\setminus D)}{\pi}.
$$

The leftover area includes any parts of the two boundaries that belong to neither image.

## Depends on

- [Biholomorphic maps between open sets of the plane](is-biholomorphic-on.md): conformal maps here are holomorphic bijections with holomorphic inverse, using the coordinate $1/z$ at infinity.
- [Open unit disc](unit-disk.md): write $\mathbb D=\{|z|<1\}$; the exterior unit disc, including $\infty$, is its image under $z\mapsto 1/z$ on the sphere.
- [Riemann mapping theorem](riemann-mapping-normalized.md) gives the disc maps defining $r_U(a)$, $r_V(b)$, $F$ and $G$, and the uniqueness that makes $|f'(0)|$ independent of the choice.
- [Extended complex plane](../../mobius-transformations/extended-complex-plane.md) gives the Riemann sphere $\widehat{\mathbb C}$ and its point $\infty$, used for $E$ and $K$.
- [A Möbius transformation is a bijection of the extended complex plane](../../mobius-transformations/mobius-transformation-of-the-extended-plane.md) gives the map $M$ on the sphere.
- [Planar area](../../../../Geometry/discrete-geometry/packings-and-coverings/universal-planar-covers/lebesgue-s-universal-covering-problem/planar-area.md) gives the area of $K\setminus D$.

## Proof depends on

- [Riemann mapping theorem](riemann-mapping-normalized.md): disc maps onto $U$ and $V$, composed with $M$, give $F$ and $G$.
- [Automorphisms of the open unit disc](../unit-disc-automorphisms.md): two disc maps with the same marked image point differ by a rotation of the parameter.
- [Laurent expansion on an annulus](../../cauchy-theory/isolated-singularities-laurent-series-and-residues/laurent-expansion.md): the expansion of $G$ on the exterior unit disc.
- [Taylor coefficients of an injective disc map with finite image area](../univalent-functions/integral-means-and-integrability/taylor-coefficients-of-a-univalent-map-with-finite-image-area.md): the area of $D$ in terms of the $a_j$.
- [Green's theorem](../../../real-functions/multivariable-calculus/integration-in-several-variables/greens-theorem.md): the area enclosed by the loop $G(Re^{it})$ for $R>1$.
- [Continuity from below for increasing families of sets](../../../../MeasureTheory/measures/measures-and-countable-additivity/continuity-of-measures/tendsto-measure-i-union-at-top.md): the passage to the limit $R\downarrow1$.
- [Parseval's identity on the circle](../../../harmonic-analysis/fourier-series/convergence-of-fourier-series/parseval-identity-on-the-circle.md): the coefficient sums on circles.

## Expansion

A good expansion links:

- The exterior area theorem: if $G(z)=cz+c_0+\sum_{j\ge1}b_jz^{-j}$ maps the exterior unit disc, including $\infty$, conformally onto $E$, then $\operatorname{area}(\widehat{\mathbb C}\setminus E)=\pi\big(|c|^2-\sum_{j\ge1}j|b_j|^2\big)$.
- The conformal radius $r_U(a)$ of a marked simply connected domain, well defined because disc automorphisms fixing $0$ are rotations.

## Sources

The main result is derived here.
