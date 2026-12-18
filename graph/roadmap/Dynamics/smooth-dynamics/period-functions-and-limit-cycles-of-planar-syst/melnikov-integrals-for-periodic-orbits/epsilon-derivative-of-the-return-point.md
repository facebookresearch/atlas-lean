# Epsilon-derivative of the return point

Consider an autonomous perturbation $\dot x = f(x) + \varepsilon g(x, \varepsilon)$ on an open subset of the [Euclidean plane](../../../low-dimensional-dynamics/poincar-bendixson-theorem/plane.md), with $f$ and $g$ [continuously differentiable](../../../../Analysis/calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md) and real parameter $\varepsilon$ near zero. Suppose the unperturbed system $\dot x = f(x)$ has a [period annulus](period-annulus-of-a-planar-system.md), let $\Phi(t, x, \varepsilon)$ be the [local flow](../../../../Geometry/differential-geometry/differentiable-manifolds/integral-curves/integral-curves-and-flows/exists-mem-nhds-ioo-prod-subset-maximal.md) of the perturbed equation, and set $\Phi(t, x) = \Phi(t, x, 0)$. Fix a point $x$ in the annulus, let $x(t) = \Phi(t, x)$ be its unperturbed periodic orbit of period $T(x)$, and let $\alpha_x, \beta_x$ be the moving-frame [coefficients](transverse-coefficient-of-the-variational-equation.md) along $x(t)$. Let $\Sigma$ be a smooth section through $x$ transversal to $f$, let $\tau(x, \varepsilon)$ be the [return time](return-time-to-a-transversal-hypersurface.md) to $\Sigma$ near one period with $\tau(x, 0) = T(x)$, and set $P_\Sigma(x, \varepsilon) = \Phi(\tau(x, \varepsilon), x, \varepsilon)$. With $J(u_1, u_2) = (-u_2, u_1)$, $f^\perp(x) = Jf(x)$, and $f \wedge g = f_1 g_2 - f_2 g_1$, the [partial derivative](../../../../Physics/classical-mechanics/hamiltonian-and-lagrangian-mechanics/coordinate-derivative.md) $\partial_\varepsilon[P_\Sigma(x, \varepsilon) - x]|_{\varepsilon=0}$ equals

$$
\bigl(\partial_\varepsilon \tau(x, 0) + N(x) + \alpha_x(T(x)) M(x)\bigr) f(x) + M(x) f^\perp(x),
$$

where $M(x)$ is the [Melnikov integral](melnikov-integral-for-an-autonomous-planar-perturbation.md) and $N(x)$ is given by the [oriented interval integrals](../../../../MeasureTheory/integration/oriented-interval-integral.md)

$$
N(x) = \int_0^{T(x)} \frac{f(x(s)) \cdot g(x(s), 0)}{\|f(x(s))\|^2}\,ds - \int_0^{T(x)} \alpha_x(s)\,\frac{f(x(s)) \wedge g(x(s), 0)}{\beta_x(s)\,\|f(x(s))\|^2}\,ds.
$$

## Depends on

- [The Euclidean plane](../../../low-dimensional-dynamics/poincar-bendixson-theorem/plane.md)
- [Continuous differentiability on a set](../../../../Analysis/calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)
- [Period annulus of a planar system](period-annulus-of-a-planar-system.md)
- [Local flow](../../../../Geometry/differential-geometry/differentiable-manifolds/integral-curves/integral-curves-and-flows/exists-mem-nhds-ioo-prod-subset-maximal.md)
- [Transverse coefficient of the planar variational equation](transverse-coefficient-of-the-variational-equation.md)
- [Return time to a transversal hypersurface](return-time-to-a-transversal-hypersurface.md)
- [Coordinate Derivative](../../../../Physics/classical-mechanics/hamiltonian-and-lagrangian-mechanics/coordinate-derivative.md)
- [Melnikov integral for an autonomous planar perturbation](melnikov-integral-for-an-autonomous-planar-perturbation.md)
- [Oriented interval integral](../../../../MeasureTheory/integration/oriented-interval-integral.md)

## Proof depends on

- [Jacobian matrix](../../../../Analysis/real-functions/multivariable-calculus/jacobian-matrix/jacobian-matrix.md)
- [Transverse component of the variational solution after one period](transverse-component-of-the-variational-solution.md)

## Expansion

- Prove that differentiating $P_\Sigma(x, \varepsilon) - x = \Phi(\tau(x, \varepsilon), x, \varepsilon) - x$ with respect to $\varepsilon$ at $\varepsilon = 0$ gives $\partial_\varepsilon \tau(x, 0) f(x) + \partial_\varepsilon \Phi(T(x), x, \varepsilon)|_{\varepsilon=0}$ (Teschl, 2012, §12.4, (12.53), p. 326).
- Prove that for every time $t$ in the existence interval of $x(t)$, the derivative $x_\varepsilon(t) = \partial_\varepsilon \Phi(t, x, \varepsilon)|_{\varepsilon=0}$ solves the inhomogeneous variational equation $\dot x_\varepsilon(t) = A(t)x_\varepsilon(t) + g(x(t), 0)$ with $x_\varepsilon(0) = 0$, where $A(t)$ is the [Jacobian matrix](../../../../Analysis/real-functions/multivariable-calculus/jacobian-matrix/jacobian-matrix.md) of $f$ at $x(t)$ (stated without proof in Teschl, 2012, §12.4, (12.54), p. 326).
- Evaluate $x_\varepsilon(T(x))$ via [Transverse component of the variational solution after one period](transverse-component-of-the-variational-solution.md) and combine with the previous two steps (Teschl, 2012, §12.4, (12.59), p. 326).

## Sources

- Gerald Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf#page=337), AMS Graduate Studies in Mathematics 140 (2012), author's preliminary version (PDF SHA-256 `362433156525216abf596c17ce843204510e96d57afa4284a37c7aa5a9ffc36e`), §12.4, pp. 325–326, (12.52)–(12.54) and (12.59).
