# Blaschke products from moduli on two disc geodesics

Take two distinct complete geodesics of the Poincaré disc: diameters or circular arcs meeting the unit circle orthogonally. On a nonempty open subarc of each, observe the labeled absolute values of a **pure Blaschke product** $B$, finite or infinite, including unimodular constants. Throughout, partners differing only by a unimodular constant are identified: a distinct pair means distinct modulo phase. No singular inner or outer factor is allowed.

Let $S_1,S_2$ be the antiholomorphic reflections fixing the two geodesics pointwise, $T=S_2S_1$, and $m$ the zero multiplicity function of $B$ (zero at every nonzero-value point). The following rule gives **all** partners. Partition the disc into orbits $O$ of the integer powers of $T$. The reflection $S_1$ pairs $O$ with $O^*=S_1O$. Leave multiplicities on self-paired orbits unchanged. For each remaining unordered pair, orient it once and add the same integer $j$ to every multiplicity on $O$, subtracting $j$ from every multiplicity on $O^*$. The choices are independent with bounds

$$-\min_{z\in O} m(z)\ \le j\le\ \min_{z\in O^*} m(z).$$

Take the Blaschke product of the resulting multiset. No further convergence or phase test is needed.

- **Geodesics intersecting in the disc.** At angle $\theta$, an irrational $\theta/\pi$ gives uniqueness even for infinite products. If $\theta/\pi=p/q$ in lowest terms, the smallest finite degree admitting distinct partners, modulo phase, is $q$.
- **Geodesics disjoint in the disc.** Finite products are always determined, even among all pure Blaschke products, but there are infinite partners in both disjoint cases. Cancel all common zeros of a distinct pair, including multiplicity. For each of the two products, let $N(r)$ be the number of its remaining zeros in $|z|\le r$, counted with multiplicity. If the geodesics have disjoint sets of ideal endpoints (endpoints on the unit circle), let $\ell$ be the translation length of $T$, that is $\inf_zd(z,Tz)$ for the Poincaré metric $d$ of curvature $-1$. Then

$$N(r)\ \ge\ \frac{2}{\ell}\log\frac1{1-r}-O(1)\qquad (r\uparrow1).$$

The coefficient is sharp, with equality up to $O(1)$ for a pair of infinite products. Thus a product whose total zero count has a smaller lower asymptotic ratio to $\log(1/(1-r))$ has no nontrivial partner.
- **One common ideal endpoint.** Here, for each of the two products, $N(r)\ge c(1-r)^{-1/2}$ near one, for some pair-dependent $c>0$, and this order is attained. In particular the condition $\sum_{B(a)=0}(1-|a|)^{1/2}<\infty$, counting multiplicity, guarantees uniqueness among all pure Blaschke products. The exponent $1/2$ is included in the uniqueness assertion. For every $s>1/2$ there are distinct partners satisfying $\sum (1-|a|)^s<\infty$; at $s=1/2$ the examples' sums diverge.

## Depends on

- [Open unit disc](../../geometric-function-theory/riemann-mapping-theorem/unit-disk.md)
- [The Poincaré ball model](../../../../Geometry/metric-geometry/hyperbolic-geometry/hyperbolic-space/poincare-ball-model/poincare-ball.md): at dimension 2, for the geodesics and the metric $d$
- [Displacement and axes of an isometry](../../../../Geometry/metric-geometry/nonpositive-curvature/cat-0-spaces/displacement-and-axes-of-an-isometry.md): translation length as least displacement
- [Blaschke products](blaschke-product.md)
- [Infinite Blaschke products](is-infinite-blaschke-data.md)

## Proof depends on

- [Identity theorem for holomorphic maps between one-dimensional complex manifolds](../../../../Geometry/differential-geometry/differentiable-manifolds/complex-geometry/identity-and-open-mapping-theorems-for-holomorph/eq-of-frequently-eq.md)
- [Blaschke factors](blaschke-factor.md)
- [Images of plane circles and lines under Möbius transformations](../../mobius-transformations/mobius-transformations-map-circles-and-lines-to-circles-and-lines.md)
- [Geodesic lines in the hyperbolic upper half-space](../../../../Geometry/metric-geometry/hyperbolic-geometry/hyperbolic-space/half-space-geodesic-lines.md)

## Expansion

A good expansion links:

- a page stating that a pure Blaschke product is determined up to a unimodular constant by its zero multiplicity function, and that $|B(z)|=\prod_a|z-a|/|1-\bar az|$ over its zeros with multiplicity;
- a page on the antiholomorphic reflection in a geodesic of the disc, with the invariance of $|z-a|/|1-\bar az|$ under disc automorphisms and under these reflections;
- a page giving the normal forms of the product of two reflections in distinct geodesics: a rotation, a parabolic translation or a hyperbolic dilation (the last two in the half-plane coordinate $w\mapsto(i-w)/(i+w)$ of Teschl, §3.4, (3.89), printed p. 120);
- a page stating the depth identity $1-|F(z)|^2=(1-|c|^2)(1-|z|^2)/|1-\bar cz|^2$ for $F(z)=e^{it}(z-c)/(1-\bar cz)$.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, second edition](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=132), AMS Graduate Studies in Mathematics 157 (2014), §3.4, (3.89), printed p. 120, for the conformal coordinate between the upper half-plane and unit disc. The main result is derived here.
