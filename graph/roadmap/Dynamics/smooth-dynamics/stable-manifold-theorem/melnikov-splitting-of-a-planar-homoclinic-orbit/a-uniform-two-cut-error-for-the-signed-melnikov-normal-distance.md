# A uniform two-cut error for the signed Melnikov normal distance

Let $\gamma$ be a nonconstant homoclinic orbit of a smooth planar field $f$ tending at both ends to a saddle with eigenvalues $\lambda_s\lt0\lt\lambda_u$. Fix $a=\gamma(0)$ with $f(a)\ne0$. For the smooth perturbation

$$
\dot x=f(x)+\varepsilon g(\tau-t_0,x,\varepsilon),\qquad \dot\tau=1,
\qquad \tau,t_0\in\mathbb R/(2\pi\mathbb Z),
$$

use the local cuts of the continued saddle branches on the normal line through $a$ at $\tau=0$. Write $z=x^-(t_0,\varepsilon)-x^+(t_0,\varepsilon)$, unstable minus stable. With $J(u_1,u_2)=(-u_2,u_1)$ set

$$
\Delta_a(t_0,\varepsilon)=\det(f(a),z),\qquad
d_a(t_0,\varepsilon)=\frac{Jf(a)}{\|f(a)\|}\cdot z.
$$

For independent cutoffs $R,S\ge0$ truncate the [homoclinic Melnikov integral](homoclinic-melnikov-integral.md) to

$$
M_a^{R,S}(t_0)=\int_{-R}^{S}\exp\!\left(-\int_0^s\operatorname{div}f(\gamma(r))\,dr\right)
\det\!\bigl(f(\gamma(s)),g(s-t_0,\gamma(s),0)\bigr)\,ds.
$$

Write $M_a$ for the full integral and $\|h\|_{C^1}=\max(\sup|h|,\sup|h'|)$ on the phase circle, with derivative in $t_0$.

For every $0\lt\alpha\lt\lambda_u$ and $0\lt\beta\lt-\lambda_s$ there are $C,\varepsilon_0>0$ such that whenever $R,S\ge0$ and $|\varepsilon|\lt\varepsilon_0$,

$$
\left\|d_a(\cdot,\varepsilon)-\frac{\varepsilon M_a^{R,S}}{\|f(a)\|}\right\|_{C^1}
\le C\left(\varepsilon^2+|\varepsilon|\bigl(e^{-\beta R}+e^{-\alpha S}\bigr)\right).
$$

In particular the bound holds pointwise at every offset. With no truncation, as $\varepsilon\to0$,

$$
d_a(\cdot,\varepsilon)=\frac{\varepsilon M_a}{\|f(a)\|}+O(\varepsilon^2),\qquad
\Delta_a(\cdot,\varepsilon)=\varepsilon M_a+O(\varepsilon^2),
$$

both in $C^1$ of the offset.

## Depends on

- [Smooth normal cuts of the continued saddle branches](normal-cuts-of-the-continued-saddle-branches.md)
- [Signed displacement of the unstable and stable branches on a normal line](signed-displacement-of-the-two-branches.md)
- [Homoclinic Melnikov integral with a phase shift](homoclinic-melnikov-integral.md)
- [Planar determinant for Hippocrates' lunes](../../../../Geometry/euclidean-geometry/area-and-volume/lune-of-hippocrates/det2.md)
- [Divergence of a vector field](../../../../Probability/stochastic-calculus/fokker-planck-equation/divergence.md)
- [Oriented interval integral](../../../../MeasureTheory/integration/interval-circle-and-periodic-integrals/oriented-interval-integral.md)
- [Continuous differentiability on a set](../../../../Analysis/calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)

## Proof depends on

- [Differentiable Melnikov tails uniform in offset](differentiable-melnikov-tails-uniform-in-offset.md)
- [The homoclinic Melnikov integral is the first variation of signed splitting](first-variation-of-the-homoclinic-displacement.md)
- [Matching the branch variations at a Melnikov zero](normal-boundary-data-for-the-branch-variations.md): the bounded half-line variations are defined for every offset.
- [The bounded adjoint line along a planar saddle loop](weighted-normal-along-a-saddle-loop.md)
- [Extreme value theorem](../../../../Topology/compactness/extreme-value-theorem/exists-is-max-on.md)
- [Symmetry of mixed partial derivatives (Clairaut's theorem)](../../../../Analysis/real-functions/multivariable-calculus/partial-and-directional-derivatives/partial-derivatives-and-symmetry-of-mixed-partia/iterated-partial-deriv-commute.md)
- [Taylor's theorem with the Lagrange remainder](../../../../Analysis/real-functions/differential-calculus/mean-value-and-taylor-theorems/taylor-theorem-with-lagrange-remainder.md)

## Expansion

- Bound the quadratic remainders for the displacement and its offset derivative on one compact parameter strip. Keep the two truncation errors separate.

## Sources

The uniform error bounds are derived here. For the splitting and integral conventions: [Gerald Teschl, *Ordinary Differential Equations and Dynamical Systems* (author-hosted preliminary version, AMS GSM 140, §13.3, pp. 334–337, (13.10), (13.12)–(13.13), (13.20)–(13.22))][teschl2012ode] (not read; unverified).

[teschl2012ode]: https://doi.org/10.1090/gsm/140
