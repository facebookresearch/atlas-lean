# Transverse component of the variational solution after one period

Consider the autonomous perturbation $\dot x = f(x) + \varepsilon g(x, \varepsilon)$ on an open set of the plane, with $f$ and $g$ continuously differentiable and real parameter $\varepsilon$ near zero. Suppose the unperturbed equation $\dot x = f(x)$ has a [period annulus](period-annulus-of-a-planar-system.md). Let $\Phi(t, x, \varepsilon)$ be the flow of the perturbed equation, so $\Phi(0, x, \varepsilon) = x$, and write $\Phi(t, x) = \Phi(t, x, 0)$. Let $x_0$ be a point in the annulus and $x(t) = \Phi(t, x_0)$ the unperturbed periodic solution starting at $x_0$, with period $T(x_0)$ and $A(t)$ the [Jacobian matrix](../../../../Analysis/real-functions/multivariable-calculus/jacobian-matrix/jacobian-matrix.md) of $f$ at $x(t)$. Let $\Pi_{x_0}$ be the [principal matrix solution](transverse-coefficient-of-the-variational-equation.md) of the first variational equation along $x(t)$, with [coefficients](transverse-coefficient-of-the-variational-equation.md) $\alpha_{x_0}$ and $\beta_{x_0}$. Write $J(u_1, u_2) = (-u_2, u_1)$ and $f^\perp(x) = Jf(x)$, and write $f \wedge g$ for the scalar wedge $f_1 g_2 - f_2 g_1$. Along the nonconstant orbit $x(t)$ the vector $f(x(t))$ is nonzero. Let $x_\varepsilon$ be the solution of $\dot x_\varepsilon(t) = A(t) x_\varepsilon(t) + g(x(t), 0)$ with $x_\varepsilon(0) = 0$. Then

$$
x_\varepsilon(T(x_0)) = (N(x_0) + \alpha_{x_0}(T(x_0)) M(x_0)) f(x_0) + M(x_0) f^\perp(x_0),
$$

where $M(x_0)$ is the [Melnikov integral](melnikov-integral-for-an-autonomous-planar-perturbation.md) and

$$
N(x_0) = \int_0^{T(x_0)} \frac{f(x(s)) \cdot g(x(s), 0)}{|f(x(s))|^2}\,ds - \int_0^{T(x_0)} \alpha_{x_0}(s)\,\frac{f(x(s)) \wedge g(x(s), 0)}{\beta_{x_0}(s)\,|f(x(s))|^2}\,ds.
$$

## Depends on

- [Period annulus of a planar system](period-annulus-of-a-planar-system.md)
- [Melnikov integral for an autonomous planar perturbation](melnikov-integral-for-an-autonomous-planar-perturbation.md)
- [Transverse coefficient of the planar variational equation](transverse-coefficient-of-the-variational-equation.md)
- [The Euclidean plane](../../../low-dimensional-dynamics/poincar-bendixson-theorem/plane.md)
- [Jacobian matrix](../../../../Analysis/real-functions/multivariable-calculus/jacobian-matrix/jacobian-matrix.md)

## Proof depends on

- [Transverse coefficient of the planar variational equation](transverse-coefficient-of-the-variational-equation.md)
- [Variation of constants for time-varying linear systems](../../../../Analysis/ordinary-differential-equations/linear-systems-and-fundamental-matrices/variation-of-parameters-time-varying.md)

## Expansion

- Prove that $\int_0^{T(x_0)}\Pi_{x_0}(T(x_0),s)\,g(x(s),0)\,ds=(N(x_0)+\alpha_{x_0}(T(x_0))M(x_0))f(x_0)+M(x_0)f^\perp(x_0)$ (stated without proof in Teschl, 2012, Section 12.4, (12.56), p. 326).

## Sources

- Gerald Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf#page=337), AMS Graduate Studies in Mathematics 140, author's preliminary version, §12.4, p. 326, (12.54)–(12.58), especially (12.56).
