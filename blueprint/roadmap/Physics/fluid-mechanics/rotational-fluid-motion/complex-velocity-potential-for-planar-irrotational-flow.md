# Complex velocity potential for steady two-dimensional irrotational incompressible flow

On a planar domain $D \subseteq \mathbb{C}$, a steady two-dimensional incompressible irrotational velocity field $(u, v)$ is locally encoded by a holomorphic complex potential $w(z) = \phi(x, y) + i\psi(x, y)$ whose complex derivative is $w'(z) = u - iv$.

Let $D \subseteq \mathbb{C} \cong \mathbb{R}^2$ be a nonempty open connected set, and let $(u, v) \in C^1(D;\mathbb{R}^2)$ be a steady two-dimensional velocity field satisfying **incompressibility** and **irrotationality**:

$$
\frac{\partial u}{\partial x} + \frac{\partial v}{\partial y} = 0, \qquad \frac{\partial v}{\partial x} - \frac{\partial u}{\partial y} = 0 \qquad \text{on } D.
$$

Spatial derivatives are ordinary ambient real derivatives in the coordinate directions $1$ and $i$.

**1. Complex velocity.** The complex-valued function $W(z) = u(x, y) - i v(x, y)$ ($z = x + iy \in D$) satisfies the Cauchy–Riemann equations and is therefore holomorphic on $D$.

**2. Complex potential.** Whenever $D$ is simply connected (or locally on any disk of positive radius contained in $D$), there exists a holomorphic **complex velocity potential** $w : D \to \mathbb{C}$, or on that disk, unique up to an additive complex constant on the relevant connected domain, such that $w'(z) = W(z) = u - iv$. More generally, any two primitives on any nonempty open connected subdomain $S \subseteq D$ differ there by a complex constant, and adding a complex constant preserves the primitive property. Writing $w(x + iy) = \phi(x, y) + i\psi(x, y)$ with real harmonic functions $\phi, \psi$, the Cauchy–Riemann identities yield

$$
u = \frac{\partial\phi}{\partial x} = \frac{\partial\psi}{\partial y}, \qquad v = \frac{\partial\phi}{\partial y} = -\frac{\partial\psi}{\partial x}, \qquad \Delta\phi = \Delta\psi = 0.
$$

These component identities and harmonicity hold for every primitive on every such subdomain $S$.

At nonstagnation points, where $W(z) \ne 0$, tangent directions to level curves of the **velocity potential** $\phi$ are orthogonal to tangent directions to level curves of the **stream function** $\psi$, and every $C^1$ curve along which $\psi$ is constant is tangent to $(u, v)$ (a streamline) at its nonstagnation points. Precisely, for a curve $\gamma:(a,b)\to S$ with $a<b$ and constant $\psi\circ\gamma$, its tangent satisfies $\gamma'(t)=s(u(\gamma(t))+iv(\gamma(t)))$ for some real $s$ whenever $W(\gamma(t))\ne0$.

On a multiply connected exterior domain $D$, $W(z) = u - iv$ remains single-valued holomorphic while $w(z)$ can be multi-valued with period $\Gamma + i Q$ around an enclosed hole, where $\Gamma = \oint_C (u\,dx + v\,dy)$ is the circulation and $Q = \oint_C (u\,dy - v\,dx)$ is the signed enclosed volume flux. More precisely, for every $C^1$ loop $\gamma:[0,1]\to D$, oriented by increasing parameter and satisfying $\gamma(0)=\gamma(1)$, a continuation $F$ with $F(0)=0$ exists that locally agrees along $\gamma$ with holomorphic primitives on disks contained in $D$. Every such continuation has increment

$$
F(1)-F(0)=\int_0^1 W(\gamma(t))\gamma'(t)\,dt=\Gamma+iQ.
$$

Loop derivatives are taken within $[0,1]$, including one-sided endpoint derivatives. A nonzero period prevents a globally single-valued holomorphic potential. The period is purely real when $Q=0$, in particular around an impermeable source-free body when impermeability along $C$ means $u\,dy-v\,dx=0$ pointwise.

## Expansion

Check directly that $\partial_x u = \partial_y(-v)$ is incompressibility and $\partial_y u = -\partial_x(-v)$ is zero vorticity, so $W = u - iv$ is holomorphic by Looman–Menchoff / $C^1$ Cauchy–Riemann. Check $(u, v)\cdot\nabla\psi = u\partial_x\psi + v\partial_y\psi = 0$ so streamlines lie on level sets of $\psi$.

Statement prerequisites:

- [The vorticity equation of an ideal incompressible fluid](vorticity-equation-of-an-ideal-incompressible-fluid.md)

## Sources

- G. K. Batchelor, *An Introduction to Fluid Dynamics* (Cambridge University Press, 1967), Chapter 6, pp. 378–420, [Cambridge Core](https://doi.org/10.1017/CBO9780511800955).
- L. D. Landau and E. M. Lifshitz, *Fluid Mechanics*, 2nd ed. (Pergamon Press, 1987), Section 10, pp. 26–30.
