# Critical threshold for the one-dimensional Euler–alignment system

Carrillo–Choi–Tadmor–Tan give a sharp threshold for the pressureless Euler–alignment system on the line, the hydrodynamic system of Cucker–Smale flocking: if $\partial_x u_0 \ge -\psi \ast \rho_0$ everywhere the system has a global classical solution, and if $\partial_x u_0 < -\psi \ast \rho_0$ at some point the solution blows up in finite time.

Let $\psi \in W^{1, \infty}(\mathbb{R})$ be an influence function that is symmetric and uniformly bounded, $0 \le \psi_m \le \psi(x) = \psi(-x) \le \psi_M$. The **Euler–alignment system** (Carrillo–Choi–Tadmor–Tan, (1.2)) for a density $\rho(x, t) \ge 0$ and a velocity $u(x, t) \in \mathbb{R}$, $x \in \mathbb{R}$, $t > 0$, is

$$
\partial_t \rho + \partial_x(\rho u) = 0, \qquad \partial_t u + u\, \partial_x u = \int_{\mathbb{R}} \psi(x - y)\bigl(u(y, t) - u(x, t)\bigr)\rho(y, t)\, dy,
$$

with initial data $(\rho(\cdot, 0), u(\cdot, 0)) = (\rho_0, u_0)$, where $\rho$ is a probability density ($\|\rho(\cdot, t)\|_{L^1} = 1$; the total mass is conserved). Here $(\psi \ast \rho_0)(x) = \int_{\mathbb{R}} \psi(x - y) \rho_0(y)\, dy$.

**Theorem (Carrillo–Choi–Tadmor–Tan, Theorem 1.1).**

1. (**Subcritical region.**) If $\partial_x u_0(x) \ge -(\psi \ast \rho_0)(x)$ for all $x \in \mathbb{R}$, then the system has a global classical solution $(\rho, u) \in C(\mathbb{R}_+; L^\infty(\mathbb{R})) \times C(\mathbb{R}_+; \dot{W}^{1, \infty}(\mathbb{R}))$.
2. (**Supercritical region.**) If there exists $x \in \mathbb{R}$ with $\partial_x u_0(x) < -(\psi \ast \rho_0)(x)$, then the solution blows up in finite time.

## Remarks

The source's claims beyond the statement above. Carrillo–Choi–Tadmor–Tan (Section 1): "We refer (1.2) as the Euler-Alignment system for short. It is realized as the hydrodynamic system of the Cucker-Smale flocking model [8, 10]." and "The hydrodynamic equations of the form (1.1) are obtained by taking moments on the kinetic equations and assuming a closure based on a monokinetic distribution, see [7, 10, 3, 4] for details." They add: "Theorem 1.1 is sharp in the sense that it provides a precise initial threshold characterized by the pointvalues of $\rho_0$ and $\partial_x u_0$". Ha–Tadmor (Section 5) take velocity moments of the kinetic equation and obtain, with stress tensor $P$ and source $S^{(1)}$, "(5.3a) $\partial_t \rho + \nabla_x \cdot (\rho u) = 0$, (5.3b) $\partial_t(\rho u) + \nabla_x \cdot (\rho u \otimes u + P) = S^{(1)}$"; they describe this hydrodynamic description as one "which is formally obtained by taking moments of the kinetic model (3.13)" (opening of Section 5). The kinetic equation is on the page [Kinetic Cucker–Smale equation and its measure solutions](kinetic-vlasov-cucker-smale-alignment-equation.md).

## Depends on

None.

## Proof depends on

None.

## Sources

- [J. A. Carrillo, Y.-P. Choi, E. Tadmor, and C. Tan, Critical thresholds in 1D Euler equations with non-local forces, *Math. Models Methods Appl. Sci.* 26 (2016), 185–206](https://doi.org/10.1142/S0218202516500068), Section 1, equation (1.2) and Theorem 1.1 (proved in Section 2).
- [S.-Y. Ha and E. Tadmor, From particle to kinetic and hydrodynamic descriptions of flocking, *Kinet. Relat. Models* 1 (2008), 415–435](https://doi.org/10.3934/krm.2008.1.415), Section 5, equations (5.3a)–(5.3b).
