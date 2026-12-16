# Epsilon-derivative of the perturbed flow solves the variational equation

Consider the autonomous perturbation $\dot x = f(x) + \varepsilon g(x, \varepsilon)$ on an open set of the plane, with $f$ and $g$ continuously differentiable and real parameter $\varepsilon$ near zero. Suppose the unperturbed equation $\dot x = f(x)$ has a [period annulus](period-annulus-of-a-planar-system.md). Let $\Phi(t, x, \varepsilon)$ be the flow of the perturbed equation, so $\Phi(0, x, \varepsilon) = x$, and write $\Phi(t, x) = \Phi(t, x, 0)$. Let $x_0$ be a point in the annulus and $x(t) = \Phi(t, x_0)$ the unperturbed periodic solution starting at $x_0$, with period $T(x_0)$ and $A(t) = df_{x(t)}$, the derivative of $f$ at $x(t)$. Then, for every fixed time $t$ at which the perturbed flow is defined, the [partial derivative](../../../../Physics/classical-mechanics/hamiltonian-and-lagrangian-mechanics/coordinate-derivative.md) $\partial_\varepsilon \Phi(t, x_0, \varepsilon)|_{\varepsilon=0}$ equals the value at time $t$ of the solution $x_\varepsilon$ of the inhomogeneous variational equation $\dot x_\varepsilon(t) = A(t) x_\varepsilon(t) + g(x(t), 0)$ with initial value $x_\varepsilon(0) = 0$. At $t = 0$ both sides equal zero.

## Depends on

- [Period annulus of a planar system](period-annulus-of-a-planar-system.md)
- [Coordinate Derivative](../../../../Physics/classical-mechanics/hamiltonian-and-lagrangian-mechanics/coordinate-derivative.md)
- [The Euclidean plane](../../../low-dimensional-dynamics/poincar-bendixson-theorem/plane.md)

## Proof depends on

None.

## Expansion

Prove that the epsilon-derivative of the perturbed flow at fixed time solves the inhomogeneous variational equation with zero initial value (used without proof in Teschl, Section 12.4, (12.54)).

## Sources

- Gerald Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf#page=337), AMS Graduate Studies in Mathematics 140, author's preliminary version, §12.4, p. 326, (12.53)–(12.54).
