# Uniform error in the signed normal distance

Let $\gamma$ be a nonconstant solution of a smooth planar field $f$ homoclinic to a saddle with eigenvalues $\lambda_s<0<\lambda_u$. Fix $a=\gamma(0)$ with $f(a)\ne0$. Use the [local cuts](normal-cuts-of-the-continued-saddle-branches.md) for the smooth perturbation $\varepsilon g(s-t_0,x,\varepsilon)$, $2\pi$-periodic in the phase. Write $z=x^-(t_0,\varepsilon)-x^+(t_0,\varepsilon)$ (unstable minus stable), $J(x,y)=(-y,x)$ and

$$
\Delta_a(t_0,\varepsilon)=\det(f(a),z),\qquad
d_a(t_0,\varepsilon)=\frac{Jf(a)}{\|f(a)\|}\cdot z.
$$

The signed distance $d_a$ and determinant displacement $\Delta_a$ satisfy

$$
d_a(t_0,\varepsilon)=\frac{\varepsilon M_a(t_0)}{\|f(a)\|}+O(\varepsilon^2),\qquad
\Delta_a(t_0,\varepsilon)=\varepsilon M_a(t_0)+O(\varepsilon^2)
$$

as $\varepsilon\to0$, uniformly in $t_0\in\mathbb R/(2\pi\mathbb Z)$. The homoclinic Melnikov integral $M_a$ converges absolutely.

More precisely, write $M_a^{R,S}$ for the same integral restricted to $[-R,S]$:

$$
M_a^{R,S}(t_0)=\int_{-R}^{S}\exp\!\left(-\int_0^s\operatorname{div}f(\gamma(r))\,dr\right)
\det\!\big(f(\gamma(s)),g(s-t_0,\gamma(s),0)\big)\,ds.
$$

For every $0<\alpha<\lambda_u$ and $0<\beta<-\lambda_s$ there are $C,\varepsilon_0>0$ such that for all $R,S\ge0$, all offsets and $|\varepsilon|<\varepsilon_0$,

$$
\left|d_a(t_0,\varepsilon)-\frac{\varepsilon M_a^{R,S}(t_0)}{\|f(a)\|}\right|
\le C\big(\varepsilon^2+|\varepsilon|(e^{-\beta R}+e^{-\alpha S})\big).
$$

## Depends on

- [Signed displacement of the unstable and stable branches on a normal line](signed-displacement-of-the-two-branches.md)
- [Homoclinic Melnikov integral with a phase shift](homoclinic-melnikov-integral.md)
- [Hyperbolic saddle](../../../../Analysis/ordinary-differential-equations/stability-and-bifurcation/lyapunov-s-direct-method/is-saddle.md)
- [Planar determinant](../../../../Geometry/euclidean-geometry/area-and-volume/lune-of-hippocrates/det2.md)
- [Divergence](../../../../Probability/stochastic-calculus/fokker-planck-equation/divergence.md)
- [Oriented interval integral](../../../../MeasureTheory/integration/interval-circle-and-periodic-integrals/oriented-interval-integral.md)

## Proof depends on

- [Smooth normal cuts of the continued saddle branches](normal-cuts-of-the-continued-saddle-branches.md)
- [The bounded adjoint line along a planar saddle loop](weighted-normal-along-a-saddle-loop.md)
- [Matching the branch variations at a Melnikov zero](normal-boundary-data-for-the-branch-variations.md): the half-line boundary problems, including at nonzero values of the integral.
- [First variation of the determinant displacement](first-variation-of-the-homoclinic-displacement.md)
- [Integral of exponential decay](../../../../Analysis/real-functions/integration/elementary-derivatives-and-integrals/integral-exp-decay.md)
- [Taylor's theorem with the Lagrange remainder](../../../../Analysis/real-functions/differential-calculus/mean-value-and-taylor-theorems/taylor-theorem-with-lagrange-remainder.md)

## Expansion

- Uniform quadratic remainder for the signed normal distance.
- Exponential truncation bound on the past tail.
- Exponential truncation bound on the future tail.

## Sources

The uniform error bounds are derived here. For the splitting and integral conventions: [Gerald Teschl, *Ordinary Differential Equations and Dynamical Systems* (author-hosted preliminary version, AMS GSM 140, §13.3, pp. 334–337, (13.10), (13.12)–(13.13), (13.20)–(13.22))][teschl2012ode] (not read; unverified).

[teschl2012ode]: https://doi.org/10.1090/gsm/140
