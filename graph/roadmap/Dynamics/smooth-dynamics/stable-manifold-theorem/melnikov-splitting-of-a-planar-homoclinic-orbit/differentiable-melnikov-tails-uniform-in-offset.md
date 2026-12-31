# Differentiable Melnikov tails uniform in offset

Let $f$ be a smooth vector field on an open subset of $\mathbb R^2$ and $\gamma$ a nonconstant solution of $\gamma'=f(\gamma)$ tending at both ends to the same saddle $p$ with eigenvalues $\lambda_s\lt0\lt\lambda_u$. Fix $a=\gamma(0)$ with $f(a)\ne0$. Let $g(\tau,x,\varepsilon)$ be smooth near the orbit and the saddle for $\varepsilon$ near zero and $2\pi$-periodic in $\tau$. For $t_0\in\mathbb R/(2\pi\mathbb Z)$ put

$$
K(s,t_0)=\exp\!\left(-\int_0^s\operatorname{div} f(\gamma(r))\,dr\right)
\det\!\bigl(f(\gamma(s)),g(s-t_0,\gamma(s),0)\bigr).
$$

The inner integral is oriented. The determinant uses the velocity as its first column. The Melnikov integral $M_a(t_0)=\int_{\mathbb R}K(s,t_0)\,ds$ converges absolutely and is smooth in the offset. For every integer $j\ge0$ its $j$th derivative is the integral of $\partial_{t_0}^j K$, obtained by replacing $g$ in the formula by $(-1)^j\partial_1^j g$.

Fix $0\lt\alpha\lt\lambda_u$ and $0\lt\beta\lt-\lambda_s$. For each integer $m\ge0$ there is a constant $C_m>0$ such that for every $0\le j\le m$, every offset and all $R,S\ge0$,

$$
\int_{-\infty}^{-R}|\partial_{t_0}^j K(s,t_0)|\,ds\le C_m e^{-\beta R},
\qquad
\int_S^\infty |\partial_{t_0}^j K(s,t_0)|\,ds\le C_m e^{-\alpha S}.
$$

In particular the two tail integrals of $K$ have the respective bounds in $C^m$ of the phase circle, using the maximum of the uniform norms of derivatives of orders zero through $m$.

## Depends on

- [Homoclinic Melnikov integral with a phase shift](homoclinic-melnikov-integral.md)
- [Is Saddle](../../../../Analysis/ordinary-differential-equations/stability-and-bifurcation/lyapunov-s-direct-method/is-saddle.md)
- [Planar determinant for Hippocrates' lunes](../../../../Geometry/euclidean-geometry/area-and-volume/lune-of-hippocrates/det2.md)
- [Divergence of a vector field](../../../../Probability/stochastic-calculus/fokker-planck-equation/divergence.md)
- [Oriented interval integral](../../../../MeasureTheory/integration/interval-circle-and-periodic-integrals/oriented-interval-integral.md)
- [Continuous differentiability on a set](../../../../Analysis/calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md): differentiate the periodic lift in $t_0$.

## Proof depends on

- [The bounded adjoint line along a planar saddle loop](weighted-normal-along-a-saddle-loop.md): the decaying vector includes the velocity as well as the integrating factor.
- [Extreme value theorem](../../../../Topology/compactness/extreme-value-theorem/exists-is-max-on.md)
- [Integral of exponential decay](../../../../Analysis/real-functions/integration/elementary-derivatives-and-integrals/integral-exp-decay.md)
- [Mean value theorem for real functions](../../../../Analysis/real-functions/differential-calculus/mean-value-and-taylor-theorems/mean-value-theorem.md)
- [Dominated convergence theorem along a countably generated filter](../../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md)

## Expansion

- Bound the offset derivatives on the past and future half-lines separately, using the corresponding strict decay rates.

## Sources

The tail estimates are derived here. For the splitting and integral conventions: [Gerald Teschl, *Ordinary Differential Equations and Dynamical Systems* (author-hosted preliminary version, AMS GSM 140, §13.3, pp. 334–337, (13.10), (13.12)–(13.13), (13.20)–(13.22))][teschl2012ode] (not read; unverified).

[teschl2012ode]: https://doi.org/10.1090/gsm/140
