# Smooth normal cuts of the continued saddle branches

Let $U\subseteq\mathbb R^2$ be open and $f:U\to\mathbb R^2$ smooth. Suppose $f(p)=0$, the eigenvalues of $Df(p)$ are $\lambda_s<0<\lambda_u$, and $\gamma:\mathbb R\to U$ solves $\gamma'=f(\gamma)$ with $\gamma(s)\to p$ at both ends. Fix $a=\gamma(0)$ with $f(a)\ne0$. For $T=2\pi$, let $g:(\mathbb R/T\mathbb Z)\times U\times(-\delta,\delta)\to\mathbb R^2$ be smooth, $\delta>0$. Use the section $\tau=0$ for

$$
\dot x=f(x)+\varepsilon g(\tau-t_0,x,\varepsilon),\qquad \dot\tau=1,
\qquad \tau,t_0\in\mathbb R/T\mathbb Z.
$$

For all phases $t_0$ and sufficiently small $|\varepsilon|$, the time-$T$ map $P$ on this section has a unique fixed point near $p$. It is a hyperbolic saddle. Its trajectory $q(s;t_0,\varepsilon)$ in the plane is $T$-periodic, with $q(s;t_0,0)=p$; the periodic orbit in the extended space is $(q(s;t_0,\varepsilon),s\bmod T)$. The local stable and unstable curves of $P$ through $q(0;t_0,\varepsilon)$ have smooth charts tangent there to the contracting and expanding eigenlines, respectively. The solution and charts depend smoothly on $(t_0,\varepsilon)$.

Choose a sufficiently large fixed integer $N$ and, if necessary, shrink the parameter interval about zero. Use fixed small intervals of chart coordinates whose images at $\varepsilon=0$ contain $\gamma(NT)$ in the interior of the stable arc and $\gamma(-NT)$ in the interior of the unstable arc. Transport these arcs by $P^{-N}$ and $P^N$, respectively. Each resulting arc has a unique transverse intersection near $a$ with

$$
L=a+\mathbb R Jf(a),\qquad J(u_1,u_2)=(-u_2,u_1).
$$

The stable cut $x^+(t_0,\varepsilon)$ and unstable cut $x^-(t_0,\varepsilon)$ are smooth, both equal to $a$ at $\varepsilon=0$. Their solutions from time zero track $q$ at the same phase exponentially in forward and backward time, respectively. Uniqueness concerns these arcs, not every return of a global manifold to $L$.

## Depends on

- [The Euclidean plane](../../../low-dimensional-dynamics/poincar-bendixson-theorem/plane.md)
- [Continuous differentiability on a set](../../../../Analysis/calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)
- [Hyperbolic saddle](../../../../Analysis/ordinary-differential-equations/stability-and-bifurcation/lyapunov-s-direct-method/is-saddle.md)
- [Maximal flow](../../../../Geometry/differential-geometry/differentiable-manifolds/integral-curves/integral-curves-of-vector-fields/maximal-mflow.md)
- [Local stable and unstable sets at a fixed point](../stable-unstable-manifolds-exist.md)
- [Fixed-phase exponential tracking](../phase-tracking-at-periodic-orbits/exponential-tracking-at-a-fixed-phase.md)

## Proof depends on

- [Open solution domain and first variation](../../../../Analysis/ordinary-differential-equations/dependence-on-initial-data/first-variation-of-a-nonautonomous-banach-ode.md)
- [Smooth dependence on initial data](../../../../Analysis/ordinary-differential-equations/dependence-on-initial-data/cont-diff-on-solutions.md)
- [Implicit function theorem](../../../../Analysis/real-functions/multivariable-calculus/inverse-and-implicit-functions/implicit-function-theorem.md)
- [A smooth stable graph from forward orbits alone](../a-smooth-stable-graph-from-forward-orbits.md)
- [Regularity of operator inversion](../../../../Analysis/calculus-in-normed-spaces/smooth-maps/regularity-of-operator-inversion.md)
- [Derivative criterion for higher smoothness](../../../../Analysis/calculus-in-normed-spaces/smooth-maps/derivative-criterion-on-an-open-set.md)

## Expansion

- Smooth parameter dependence of the local stable and unstable charts.
- Existence and smoothness of the transverse normal cuts.
- Fixed-phase exponential tracking on each half-line.

## Related topics

- [Parameter-dependent manifold charts for autonomous periodic orbits](../phase-tracking-at-periodic-orbits/local-manifold-charts-for-a-parameter-family.md)

## Sources

The smooth normal cuts of the two transported arcs are derived here. For continuation of the saddle orbit and smooth parameter dependence of its stable and unstable charts in the extended system, see [Gerald Teschl, *Ordinary Differential Equations and Dynamical Systems* (author-hosted preliminary version, AMS GSM 140, Theorem 12.10, p. 321; for the flow and phase conventions, §6.2, p. 188 and §13.3, pp. 334–335, (13.10), (13.12)–(13.13))][teschl2012ode] (not read; unverified).

[teschl2012ode]: https://doi.org/10.1090/gsm/140
