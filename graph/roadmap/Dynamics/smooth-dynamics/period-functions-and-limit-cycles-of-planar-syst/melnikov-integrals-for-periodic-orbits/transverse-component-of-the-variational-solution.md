# Transverse component of the variational solution after one period

Consider an autonomous perturbation $\dot x = f(x) + \varepsilon g(x, \varepsilon)$ on an open subset of the [Euclidean plane](../../../low-dimensional-dynamics/poincar-bendixson-theorem/plane.md), with $f$ and $g$ [continuously differentiable](../../../../Analysis/calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md) and real parameter $\varepsilon$ near zero. Suppose the unperturbed system $\dot x = f(x)$ has a [period annulus](period-annulus-of-a-planar-system.md) with [local flow](../../../../Geometry/differential-geometry/differentiable-manifolds/integral-curves/integral-curves-and-flows/exists-mem-nhds-ioo-prod-subset-maximal.md) $\Phi(t, x)$. Fix a point $x_0$ in the annulus, let $x(t) = \Phi(t, x_0)$ be the unperturbed periodic orbit of period $T(x_0)$ through $x_0$, and let $A(t)$ be the [Jacobian matrix](../../../../Analysis/real-functions/multivariable-calculus/jacobian-matrix/jacobian-matrix.md) of $f$ at $x(t)$. Let $\alpha_{x_0}$ and $\beta_{x_0}$ be the moving-frame [coefficients](transverse-coefficient-of-the-variational-equation.md) along $x(t)$, where $J(u_1, u_2) = (-u_2, u_1)$, $f^\perp(x) = Jf(x)$, and $f \wedge g = f_1 g_2 - f_2 g_1$ (along the nonconstant periodic orbit $x(t)$, $f(x(t)) \neq 0$ and $\beta_{x_0}(t) > 0$). Let $x_\varepsilon$ be the solution of the inhomogeneous variational equation $\dot x_\varepsilon(t) = A(t)x_\varepsilon(t) + g(x(t), 0)$ with initial value $x_\varepsilon(0) = 0$. Then after one period,

$$
x_\varepsilon(T(x_0)) = \bigl(N(x_0) + \alpha_{x_0}(T(x_0)) M(x_0)\bigr) f(x_0) + M(x_0) f^\perp(x_0),
$$

where $M(x_0)$ is the [Melnikov integral](melnikov-integral-for-an-autonomous-planar-perturbation.md) and $N(x_0)$ is given by the [oriented interval integrals](../../../../MeasureTheory/integration/interval-circle-and-periodic-integrals/oriented-interval-integral.md)

$$
N(x_0) = \int_0^{T(x_0)} \frac{f(x(s)) \cdot g(x(s), 0)}{\|f(x(s))\|^2}\,ds - \int_0^{T(x_0)} \alpha_{x_0}(s)\,\frac{f(x(s)) \wedge g(x(s), 0)}{\beta_{x_0}(s)\,\|f(x(s))\|^2}\,ds.
$$

## Depends on

- [The Euclidean plane](../../../low-dimensional-dynamics/poincar-bendixson-theorem/plane.md)
- [Continuous differentiability on a set](../../../../Analysis/calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)
- [Period annulus of a planar system](period-annulus-of-a-planar-system.md)
- [Local flow](../../../../Geometry/differential-geometry/differentiable-manifolds/integral-curves/integral-curves-and-flows/exists-mem-nhds-ioo-prod-subset-maximal.md)
- [Jacobian matrix](../../../../Analysis/real-functions/multivariable-calculus/jacobian-matrix/jacobian-matrix.md)
- [Transverse coefficient of the planar variational equation](transverse-coefficient-of-the-variational-equation.md)
- [Melnikov integral for an autonomous planar perturbation](melnikov-integral-for-an-autonomous-planar-perturbation.md)
- [Oriented interval integral](../../../../MeasureTheory/integration/interval-circle-and-periodic-integrals/oriented-interval-integral.md)
- [Divergence formula for transverse transport](divergence-formula-for-transverse-transport.md)

## Proof depends on

- [Variation of constants for time-varying linear systems](../../../../Analysis/ordinary-differential-equations/linear-systems-and-fundamental-matrices/variation-of-parameters-time-varying.md)

## Expansion

- Prove that for every periodic orbit in the period annulus, differentiating $\Phi(T(v), y(u, v)) = y(u, v)$, where $y(u, v) = \Phi(u, \Psi(v, x_0))$ with $\Psi$ the flow of $f^\perp$ and $T(v) = T(y(u, v))$, with respect to the transverse coordinate $v$ yields $\beta_{x_0}(T(x_0)) = 1$ (Teschl, 2012, §12.4, (12.47)–(12.51), p. 325).
- Prove that for every $s$, $g(x(s), 0) = \frac{f(x(s)) \cdot g(x(s), 0)}{\|f(x(s))\|^2} f(x(s)) + \frac{f(x(s)) \wedge g(x(s), 0)}{\|f(x(s))\|^2} f^\perp(x(s))$ (stated without proof in Teschl, 2012, §12.4, (12.55), p. 326).
- Prove that $x_\varepsilon(T(x_0)) = \int_0^{T(x_0)} \Pi_{x_0}(T(x_0), s)\, g(x(s), 0)\,ds$, where $\Pi_{x_0}(t, s)$ is the transition matrix of $\dot y = A(t)y$ ([Variation of constants for time-varying linear systems](../../../../Analysis/ordinary-differential-equations/linear-systems-and-fundamental-matrices/variation-of-parameters-time-varying.md)).

## Sources

- Gerald Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf#page=337), AMS Graduate Studies in Mathematics 140 (2012), author's preliminary version (PDF ModDate 2013-12-04, verified 2026-12-18; SHA-256 `362433156525216abf596c17ce843204510e96d57afa4284a37c7aa5a9ffc36e`), §12.4, pp. 325–326, (12.47)–(12.51) and (12.54)–(12.58).
