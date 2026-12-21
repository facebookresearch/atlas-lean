# Sharp time for exact equipartition of free wave energy in three dimensions

Let $c>0$, let the real initial displacement $g$ and velocity $h$ be test functions on $\mathbb R^3$ (smooth with compact support), and let $u\in C^2(\mathbb R\times\mathbb R^3)$ be a classical solution of $u_{tt}=c^2\Delta u$ with $u(0,x)=g(x)$ and $u_t(0,x)=h(x)$. Set $D=\operatorname{supp}g\cup\operatorname{supp}h$ and $d=\operatorname{diam}D$. The total kinetic and strain energies are

$$
 K(t)=\tfrac12\int_{\mathbb R^3} u_t(t,x)^2\,dx,\qquad V(t)=\tfrac{c^2}{2}\int_{\mathbb R^3}|\nabla u(t,x)|^2\,dx.
$$

They satisfy the doubled-time identity

$$
 2\big(K(t)-V(t)\big)=\int_{\mathbb R^3}\big[h(x)u_t(2t,x)-c^2\nabla g(x)\cdot\nabla u(2t,x)\big]\,dx.
$$

Consequently $K(t)=V(t)=(K(0)+V(0))/2$ whenever $2c|t|\ge d$. This is an exact equality, not a limit, and does not assume radial data. The time is sharp: for every $R>0$ there is **one fixed** smooth datum with $d=2R$ for which $K(t)\ne V(t)$ at positive times arbitrarily close to $R/c$ from below.

## Depends on

- [Classical wave Cauchy problem in Euclidean space](classical-wave-cauchy-problem.md)
- [Test function on an open set](../../../elliptic-equations/weak-solutions-of-elliptic-equations/is-test-function-on.md)
- [Wave Energy](../wave-energy.md)
- [Diameter of a set](../../../../fixed-point-theory/browder-g-hde-kirk-fixed-point-theorem/metric-diameter.md)

## Proof depends on

- [Kirchhoff’s formula for the three-dimensional wave equation](kirchhoff-formula.md)
- [Green's first identity](../../../../potential-theory/green-s-identities-and-green-s-functions/first-green-identity.md)
- [Huygens’ principle for the free wave](huygens-principle-for-the-free-wave.md)
- [Standard Friedrichs mollifier on Euclidean space](../../../../function-spaces/sobolev-spaces-and-variational-foundations/standard-mollifier-on-euclidean-space.md)
- [Spherical mean](spherical-mean.md)
- [Mean value theorem for real functions](../../../../real-functions/differential-calculus/mean-value-and-taylor-theorems/mean-value-theorem.md)

## Expansion

A good expansion links:

- Uniqueness of $C^2$ solutions of the Cauchy problem for $u_{tt}=c^2\Delta u$ on $\mathbb R\times\mathbb R^3$, for positive and negative times (no page yet).
- Kirchhoff's formula representing $u$ at all real times, negative times included (no page yet).
- Conservation in time of the mixed energy $\int\big(u_tv_t+c^2\nabla u\cdot\nabla v\big)\,dx$ of two solutions with compactly supported data, applied to $v(s,x)=u(2t-s,x)$ (no page yet).
- [Kirchhoff’s formula for the three-dimensional wave equation](kirchhoff-formula.md)
- [Huygens’ principle for the free wave](huygens-principle-for-the-free-wave.md)
- [Spherical mean](spherical-mean.md)
- [Wave Energy](../wave-energy.md)
- [Mean value theorem for real functions](../../../../real-functions/differential-calculus/mean-value-and-taylor-theorems/mean-value-theorem.md)

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=293), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §9.1.2, (9.1.10), printed p. 283, for the Cauchy problem for the three-dimensional wave equation, and §9.2.1, (9.2.2), printed p. 289, for the energy density of the wave equation in its local energy conservation law.

- L. E. Bobisud and J. Calvert, *Energy bounds and virial theorems for abstract wave equations*, Pacific J. Math. 47 (1973), 27–37, corollary attributed to Duffin on p. 36: compactly supported data for the odd-dimensional free wave have equal kinetic and potential energies at sufficiently large times. This credits Duffin’s theorem through the corollary.

The diameter threshold and its sharpness for a fixed datum are derived here.
