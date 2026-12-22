# Conformal maps from sector image areas

Fix finitely many labeled Borel angular windows $E_1,\ldots,E_m\subset\mathbb R/(2\pi\mathbb Z)$, each known. For a holomorphic injective map $f$ on the unit disc with $f(0)=0$, $f'(0)=1$, measure the ordinary Euclidean areas

$$A_j(r)=\operatorname{area}\,f(\{\rho e^{i\theta}:0<\rho<r,\ \theta\in E_j\}),\qquad 0<r<1.$$

For each positive integer $k$, define $M_j(k)=\int_{E_j}e^{ik\theta}\,d\theta$, using radians without a normalizing factor. **The records determine every such map if and only if, for every $k\ge1$, the numbers $M_1(k),\ldots,M_m(k)$ span $\mathbb C$ over $\mathbb R$.** It is enough to know the radii in a set with an accumulation point in $(0,1)$ or at zero. If the test fails at $k$, there are distinct normalized univalent polynomials of degree $k+1$, arbitrarily close to the identity in $C^1$ on the closed disc, with the same area records for every radius.

For polynomials of degree at most $d\ge2$, the criterion is needed only for $1\le k<d$. When it holds, sampling every window at the same $2d-2$ distinct positive radii less than one determines the map among normalized univalent polynomials of degree at most $d$, for **any** choice of those radii. This is a sufficient sample count, not a claim of minimality.

**Two sectors.** For two arcs of the same angular width $w\in(0,2\pi)$ centered at $\beta_1,\beta_2$, the test in every harmonic holds exactly when $w/(2\pi)$ and $(\beta_1-\beta_2)/\pi$ are both irrational; they need not be rationally independent. Even when it holds, the individual coefficient inversions can be badly conditioned. Write $c_k=[z^k]f'=(k+1)[z^{k+1}]f$, and call scaled radial data the real numbers $d_{j,k}$ ($k\ge0$) with $A_j(r)/r^2=\sum_{k\ge0}d_{j,k}r^k/(k+2)$ for $0<r<1$. With the earlier coefficients known, the exact amplification from Euclidean error in $(d_{1,k},d_{2,k})$ to absolute error in $c_k$ is

$$\frac{k}{4|\sin(kw/2)|\sqrt{1-|\cos(k(\beta_1-\beta_2))|}}.$$

This measures error in the radial Taylor coefficients, **not** in the raw area samples used to estimate them. For the Taylor coefficient $[z^{k+1}]f$ itself the displayed amplification is divided by $k+1$; the growth claims here refer to $c_k$. It grows at least quadratically along a subsequence when the test holds and can grow faster than every fixed power along a subsequence for suitable identifiable sectors.

## Depends on

- [Normalized univalent functions (the class $S$)](../successive-coefficients-of-starlike-functions/is-in-class-s.md)
- [Planar area](../../../../../Geometry/discrete-geometry/packings-and-coverings/universal-planar-covers/lebesgue-s-universal-covering-problem/planar-area.md)
- [Borel σ-algebra](../../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/borel.md)
- [Bochner integral](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)

## Proof depends on

- [Complex differentiability implies the Cauchy–Riemann equations](../../../cauchy-theory/cauchy-riemann-equations/cauchy-riemann-equations-at-a-point.md)
- [A function holomorphic on a closed disc is the sum of its Cauchy power series](../../../cauchy-theory/cauchy-integral-theorem-and-formula/differentiable-on-has-f-power-series-on-ball.md)
- [Lagrange interpolant](../../../../approximation-theory/polynomial-approximation-and-interpolation/lagrange-interpolation/eval-interpolant.md)
- [Smallest singular value of a matrix](../../../../../Probability/high-dimensional-probability/random-matrices/singularity-of-random-bernoulli-matrices/min.md)

## Related topics

- [Hayman–Lingham 6.78: the answer $2\pi$, attained only by the identity, as a statement](minimal-spherical-area-of-univalent-imag-2.md): this problem concerns spherical area of a whole image, not ordinary planar area resolved by labeled sectors and radii.

## Expansion

A good expansion links:

- The area formula $A_j(r)=\int_0^r\int_{E_j}|f'(\rho e^{i\theta})|^2\,d\theta\,\rho\,d\rho$, from change of variables for an injective continuously differentiable map of a plane domain.
- The expansion $A_j(r)=\sum_{a,b\ge0}c_a\overline{c_b}\,M_j(a-b)\,r^{a+b+2}/(a+b+2)$ and the resulting formula for the scaled radial data $d_{j,k}$.
- Records on a set of radii with an accumulation point in $[0,1)$ determine all $d_{j,k}$.
- The triangular structure $d_{j,k}=2\operatorname{Re}(c_kM_j(k))+R_{j,k}(c_1,\dots,c_{k-1})$.
- Sufficiency of the spanning test, and the polynomial witnesses of degree $k+1$ when it fails at $k$.
- The $2d-2$ radii statement for normalized univalent polynomials of degree at most $d$.
- The two-arc criterion, the exact amplification constant and its growth along subsequences.
- [Complex differentiability implies the Cauchy–Riemann equations](../../../cauchy-theory/cauchy-riemann-equations/cauchy-riemann-equations-at-a-point.md)
- [A function holomorphic on a closed disc is the sum of its Cauchy power series](../../../cauchy-theory/cauchy-integral-theorem-and-formula/differentiable-on-has-f-power-series-on-ball.md)
- [Lagrange interpolant](../../../../approximation-theory/polynomial-approximation-and-interpolation/lagrange-interpolation/eval-interpolant.md)
- [Smallest singular value of a matrix](../../../../../Probability/high-dimensional-probability/random-matrices/singularity-of-random-bernoulli-matrices/min.md)

## Sources

- The main result is derived here. The definitions it uses are those of the pages under Depends on.
