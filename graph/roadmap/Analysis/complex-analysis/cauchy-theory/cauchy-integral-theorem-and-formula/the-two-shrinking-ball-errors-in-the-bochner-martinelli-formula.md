# The two shrinking-ball errors in the Bochner–Martinelli formula

Fix an interior point $z$ of a bounded smoothly bounded open set $U\subset\mathbb C^n$, $n\ge1$, and a complex function $f$ smooth up to the boundary. Write $v=\zeta-z$, $\rho=\|v\|_2$, and let $A_j$ be the ordered wedge $d\bar\zeta_1\wedge d\zeta_1\wedge\cdots\wedge d\bar\zeta_n\wedge d\zeta_n$ with only $d\bar\zeta_j$ omitted. The Bochner–Martinelli form in the integration variable is

$$\omega(\zeta,z)=\frac{(n-1)!}{(2\pi i)^n\rho^{2n}}\sum_{j=1}^n\bar v_j A_j\qquad(\zeta\ne z).$$

Let $h$ be the scalar density defined off $z$ by $\bar\partial f\wedge\omega=h\,dV$, with $dV$ the ordinary real volume form in the order $x_1,y_1,\ldots,x_n,y_n$. As $r\downarrow0$ with $\overline B_r(z)\subset U$, the volume integral lost by deleting the ball tends to zero absolutely:

$$\int_{B_r(z)\setminus\{z\}} |h|\,dV\longrightarrow0.$$

On the outward-oriented sphere the error from replacing the data by their center value satisfies

$$\left|\int_{\partial B_r(z)}(f(\zeta)-f(z))\,\omega(\zeta,z)\right|\le C r$$

for all sufficiently small $r$, with $C$ independent of $r$. This estimate concerns the sphere remainder, not the integral of the constant term.

## Depends on

- [Coordinate Wedge](../../../../Geometry/differential-geometry/differentiable-manifolds/differential-forms-and-integration/differential-forms-up-to-a-smooth-boundary/coordinate-wedge.md): the bar and unbarred coordinate one-forms are kept in the indicated order, including the unbarred one in position $j$.
- [Bar Deriv Along](../../several-complex-variables/wirtinger-derivatives-and-the-cauchy-green-trans/bar-deriv-along.md): the coefficients of $\bar\partial f$ are its barred coordinate derivatives.
- [Open ball in a pseudometric space](../../../../Topology/metric-spaces/metric-open-ball.md): the ball uses the Euclidean norm in real dimension $2n$.
- [Outward-first orientation of the boundary](../../../../Geometry/differential-geometry/differentiable-manifolds/differential-forms-and-integration/stokes-theorem-on-manifolds-with-boundary/outward-first-boundary-orientation.md): use the sphere as the boundary of the ball, not as the inner boundary of the punctured domain.
- [Continuous differentiability on a set](../../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md): smoothness supplies continuous first real derivatives near the fixed point.

## Proof depends on

- [Extreme value theorem](../../../../Topology/compactness/extreme-value-theorem/exists-is-max-on.md): on a fixed closed ball about $z$ inside $U$, the first derivatives have bounded norm. In $\bar\partial f\wedge\omega$, only the $j$-th barred derivative contributes to the term with $A_j$. Since $|v_j|\le\rho$, the absolute density is bounded by $C_1\rho^{1-2n}$ off the center.
- [Product integral as an iterated integral](../../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/product-integral-as-an-iterated-integral.md): an open ball of radius $s$ lies in a product of $2n$ intervals of length $2s$, of volume $(2s)^{2n}$. On the annulus $s/2\le\rho<s$, the density bound is at most $C_1(s/2)^{1-2n}$. Its integral there is thus at most $C_2s$.
- [The geometric series of a real ratio r with |r| < 1 sums to 1/(1 − r)](../../../sequences-and-series/convergence/limits-of-specific-sequences-and-partial-sums/geometric-series-convergence.md): sum this estimate over $s=r, r/2, r/4,\ldots$. The annuli cover the punctured ball, and their bounds sum to $2C_2 r$. This proves integrability at the singularity and the shrinking-ball limit.
- [Mean value theorem for real functions](../../../real-functions/differential-calculus/mean-value-and-taylor-theorems/mean-value-theorem.md): apply the real mean value theorem on the segment from $z$ to $\zeta$ to the real and imaginary parts. The derivative bound gives $|f(\zeta)-f(z)|\le C_3 r$ throughout the ball.
- [Stokes’ theorem for a smooth manifold with boundary](../../../../Geometry/differential-geometry/differentiable-manifolds/differential-forms-and-integration/stokes-theorem-on-manifolds-with-boundary/stokes-for-a-smooth-manifold-with-boundary.md): on $\partial B_r$ freeze the denominator at $r^{2n}$ **before** applying Stokes. The resulting numerator $(f-f(z))\sum_j\bar v_j A_j$ is smooth throughout the ball. Its derivative is $(2i)^n$ times $n(f-f(z))+\sum_j\bar v_j\,\partial_{\bar\zeta_j}f$, times $dV$: in each summand the missing barred differential crosses an even number of factors. Apply Stokes to real and imaginary parts.
- [Norm of an integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/norm-integral-le-integral-norm.md): the modulus of the last density is bounded by $C_4 r$. After restoring the prefactor, the sphere error is at most $C_5 r^{-2n}r\,V(B_r)$, hence at most $2^{2n}C_5 r$ by the cube bound. No value of the integral of the bare kernel on the sphere is needed.

## Sources

- Jiří Lebl, [*Tasty Bits of Several Complex Variables*](https://www.jirka.org/scv/scv.pdf#page=158), v4.5 (December 9, 2026), §5.1, Theorem 5.1.1 and the orientation convention, p. 157; the shrinking-ball volume limit in the proof, p. 158; and the sphere remainder estimate in the proof, [p. 159](https://www.jirka.org/scv/scv.pdf#page=159). Proving absolute integrability of the singular volume term is posed as an exercise in Exercise 5.1.1, p. 158. The dyadic-annulus proof is supplied here.
