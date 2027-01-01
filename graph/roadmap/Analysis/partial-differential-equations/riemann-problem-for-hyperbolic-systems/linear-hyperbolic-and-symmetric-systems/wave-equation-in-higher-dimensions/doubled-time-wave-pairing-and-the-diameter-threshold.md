# Doubled-time wave pairing and the diameter threshold

Let $c>0$ and let $g,h$ be smooth, compactly supported real functions on $\mathbb R^3$. Let $u\in C^2(\mathbb R\times\mathbb R^3;\mathbb R)$ satisfy

$$
u_{tt}=c^2\Delta_xu,\qquad u(0,x)=g(x),\qquad u_t(0,x)=h(x).
$$

Write $D=\operatorname{supp}g\cup\operatorname{supp}h$ for the union of the closed supports and $d=\operatorname{diam}D$, with $\operatorname{diam}\varnothing=0$. The kinetic and strain energies are

$$
K(t)=\tfrac12\int_{\mathbb R^3}u_t(t,x)^2\,dx,\qquad
V(t)=\tfrac{c^2}{2}\int_{\mathbb R^3}|\nabla_x u(t,x)|^2\,dx.
$$

For every $t\in\mathbb R$,

$$
2\bigl(K(t)-V(t)\bigr)=\int_{\mathbb R^3}
\bigl[h(x)u_t(2t,x)-c^2\nabla g(x)\cdot\nabla_xu(2t,x)\bigr]\,dx.
$$

Whenever $2c|t|\ge d$, including equality,

$$
K(t)=V(t)=\tfrac12\bigl(K(0)+V(0)\bigr).
$$

No radial symmetry is required.

## Depends on

- [Classical wave Cauchy problem in Euclidean space](classical-wave-cauchy-problem.md), with speed $c$ and data as above.
- [Test function on an open set](../../../elliptic-equations/weak-solutions-of-elliptic-equations/is-test-function-on.md) and [Diameter of a set](../../../../fixed-point-theory/browder-g-hde-kirk-fixed-point-theorem/metric-diameter.md).
- [Energy density and flux of a classical scalar wave](../classical-wave-energy-conservation/energy-density-and-flux-of-a-classical-wave.md) for the two terms integrated over all of space.

## Proof depends on

- [Wave Energy](../wave-energy.md) and [Finite speed of propagation and domain of dependence for the wave equation](../finite-speed-of-propagation-for-wave-equation.md) for uniqueness and bounded supports on bounded time intervals, also after time reversal.
- [Kirchhoff’s formula for the three-dimensional wave equation](kirchhoff-formula.md), [Spherical mean](spherical-mean.md) and [Huygens’ principle for the free wave](huygens-principle-for-the-free-wave.md) for dependence on a sphere rather than its interior.
- [Parameter derivative of an integral under a dominated derivative](../../../../../MeasureTheory/integration/differentiation-under-the-integral-sign/parameter-derivative-of-an-integral-under-a-dominated-derivative.md) and [Green's first identity](../../../../potential-theory/green-s-identities-and-green-s-functions/first-green-identity.md) for conservation of the mixed energy of two solutions.

## Expansion

Establish the representation at both signs of time for speed $c$. Form the mixed energy of $u(s,x)$ and $v(s,x)=u(2t-s,x)$, taking account of the minus sign in $v_s$. Treat strict separation of the sphere from the supports first, then the endpoint by continuity.

## Sources

The pairing and the diameter threshold are derived here. The historical result below concerns eventual equality, not this cutoff.

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=293), University of Toronto APM346, snapshot of 7 June 2021, §9.1.2, (9.1.10), printed p. 283, for the Cauchy problem, and §9.2.1, (9.2.2), printed p. 289, for the energy density (not read; unverified).
- L. E. Bobisud and J. Calvert, *Energy bounds and virial theorems for abstract wave equations*, Pacific J. Math. 47 (1973), 27–37, corollary attributed to Duffin on p. 36, for eventual equipartition with compactly supported data in odd dimensions (not read; unverified).
