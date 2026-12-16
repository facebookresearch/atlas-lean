# Epsilon-derivative of the return point

Consider the autonomous perturbation $\dot x = f(x) + \varepsilon g(x, \varepsilon)$ on an open set of the plane, with $f$ and $g$ continuously differentiable and real parameter $\varepsilon$ near zero. Suppose the unperturbed equation $\dot x = f(x)$ has a [period annulus](period-annulus-of-a-planar-system.md). Let $\Phi(t, x, \varepsilon)$ be the flow of the perturbed equation, so $\Phi(0, x, \varepsilon) = x$, and write $\Phi(t, x) = \Phi(t, x, 0)$. Let $x$ be a point in the annulus and $x(t) = \Phi(t, x)$ the unperturbed periodic solution starting at $x$, with period $T(x)$. Let $\Pi_x$ be the [principal matrix solution](transverse-coefficient-of-the-variational-equation.md) of the first variational equation along $x(t)$, with [coefficients](transverse-coefficient-of-the-variational-equation.md) $\alpha_x$ and $\beta_x$. Let $\Sigma$ be a section through $x$ transversal to $f$, let $\tau(x, \varepsilon)$ be the [return time](return-time-to-a-transversal-hypersurface.md) to $\Sigma$ near one period, with $\tau(x, 0) = T(x)$, and write $P_\Sigma(x, \varepsilon) = \Phi(\tau(x, \varepsilon), x, \varepsilon)$ for the return point. Write $J(u_1, u_2) = (-u_2, u_1)$ and $f^\perp(x) = Jf(x)$, and write $f \wedge g$ for the scalar wedge $f_1 g_2 - f_2 g_1$. Along the nonconstant orbit $x(t)$ the vector $f(x(t))$ is nonzero. Then the [partial derivative](../../../../Physics/classical-mechanics/hamiltonian-and-lagrangian-mechanics/coordinate-derivative.md) $\partial_\varepsilon[P_\Sigma(x, \varepsilon) - x]|_{\varepsilon=0}$ equals

$$
\left(\partial_\varepsilon\tau(x, 0) + N(x) + \alpha_x(T(x)) M(x)\right) f(x) + M(x) f^\perp(x),
$$

where $M(x)$ is the [Melnikov integral](melnikov-integral-for-an-autonomous-planar-perturbation.md) and

$$
N(x) = \int_0^{T(x)} \frac{f(x(s)) \cdot g(x(s), 0)}{|f(x(s))|^2}\,ds - \int_0^{T(x)} \alpha_x(s)\,\frac{f(x(s)) \wedge g(x(s), 0)}{\beta_x(s)\,|f(x(s))|^2}\,ds.
$$

## Depends on

- [Period annulus of a planar system](period-annulus-of-a-planar-system.md)
- [Melnikov integral for an autonomous planar perturbation](melnikov-integral-for-an-autonomous-planar-perturbation.md)
- [Return time to a transversal hypersurface](return-time-to-a-transversal-hypersurface.md)
- [Transverse coefficient of the planar variational equation](transverse-coefficient-of-the-variational-equation.md)
- [Coordinate Derivative](../../../../Physics/classical-mechanics/hamiltonian-and-lagrangian-mechanics/coordinate-derivative.md)
- [The Euclidean plane](../../../low-dimensional-dynamics/poincar-bendixson-theorem/plane.md)

## Proof depends on

- [Transverse component of the variational solution after one period](transverse-component-of-the-variational-solution.md)
- [Return time to a transversal hypersurface](return-time-to-a-transversal-hypersurface.md)

## Expansion

- Prove that for every fixed time $t$ at which the perturbed flow is defined, $\partial_\varepsilon\Phi(t,x,\varepsilon)|_{\varepsilon=0}$ is the value at time $t$ of the solution $y$ of $\dot y(s)=A(s)y(s)+g(x(s),0)$ with $y(0)=0$, where $A(s)$ is the [Jacobian matrix](../../../../Analysis/real-functions/multivariable-calculus/jacobian-matrix/jacobian-matrix.md) of $f$ at $x(s)$ (used without proof in Teschl, 2012, Section 12.4, (12.54), p. 326).

## Sources

- Gerald Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf#page=337), AMS Graduate Studies in Mathematics 140, author's preliminary version, §12.4, p. 326, (12.52)–(12.53) and (12.59).
