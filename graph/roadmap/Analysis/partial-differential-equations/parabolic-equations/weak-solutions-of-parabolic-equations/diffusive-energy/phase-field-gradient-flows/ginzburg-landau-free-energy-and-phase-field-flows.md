# Ginzburg–Landau free energy and phase-field gradient flows

The Ginzburg–Landau free energy balances interfacial gradient energy $\frac{\varepsilon^2}{2}|\nabla u|^2$ against a double-well bulk potential $F(u)$; its $L^2$ gradient flow is the non-conserved Allen–Cahn equation, while its $H^{-1}$ gradient flow is the mass-conserving Cahn–Hilliard equation.

Let $d \in \{1, 2, 3\}$, let $\Omega \subset \mathbb{R}^d$ be a bounded open domain with Lipschitz (or smooth) boundary $\partial\Omega$ and outward unit normal $\nu$ (or the periodic torus $\mathbb{T}^d$), and let $\varepsilon > 0$ be the interfacial width parameter. Let $F \in C^2(\mathbb{R}; [0, \infty))$ be a double-well potential with minima at $u = \pm 1$, prototypically the quartic Ginzburg–Landau polynomial

$$
F(u) = \frac{1}{4}(u^2 - 1)^2, \qquad f(u) = -F'(u) = u - u^3.
$$

(Singular potentials such as the Flory–Huggins logarithmic potential on $(-1, 1)$ give a closely related constrained variant.)

**(1) Ginzburg–Landau free energy and chemical potential.** For $u \in H^1(\Omega)$ with $F(u) \in L^1(\Omega)$, the free-energy functional is

$$
E(u) = \int_\Omega \left( \frac{\varepsilon^2}{2} |\nabla u(x)|^2 + F(u(x)) \right) dx.
$$

Its $L^2$-variational derivative (chemical potential) under homogeneous Neumann boundary conditions $\partial_\nu u = 0$ on $\partial\Omega$ (or periodic boundary conditions) is

$$
\mu = \frac{\delta E}{\delta u} = -\varepsilon^2 \Delta u + F'(u).
$$

**(2) Allen–Cahn equation ($L^2$ gradient flow).** Descending $E$ in $L^2(\Omega)$ yields the second-order semilinear reaction–diffusion PDE

$$
u_t = -\frac{\delta E}{\delta u} = \varepsilon^2 \Delta u - F'(u) \qquad \text{in } \Omega \times (0, T], \qquad \partial_\nu u = 0 \quad \text{on } \partial\Omega \times (0, T].
$$

For the quartic potential $F(u) = \frac{1}{4}(u^2 - 1)^2$, this reads $u_t = \varepsilon^2 \Delta u + u - u^3$.

**(3) Cahn–Hilliard equation ($H^{-1}$ gradient flow).** Descending $E$ in $H^{-1}(\Omega)$ yields the fourth-order conservative PDE

$$
u_t = \Delta \mu = \Delta\bigl(-\varepsilon^2 \Delta u + F'(u)\bigr) \qquad \text{in } \Omega \times (0, T], \qquad \partial_\nu u = \partial_\nu \mu = 0 \quad \text{on } \partial\Omega \times (0, T].
$$

## Depends on

- [Sobolev space $H^1(U)$](../../../../elliptic-equations/weak-solutions-of-elliptic-equations/mem-h1-on.md)

## Proof depends on

None.

## Sources

- [S. M. Allen and J. W. Cahn, *A microscopic theory for antiphase boundary motion and its application to antiphase domain coarsening*, Acta Metallurgica 27(6) (1979), 1085–1095](https://doi.org/10.1016/0001-6160(79)90196-2), Section 2.
- [J. W. Cahn and J. E. Hilliard, *Free Energy of a Nonuniform System. I. Interfacial Free Energy*, J. Chem. Phys. 28(2) (1958), 258–267](https://doi.org/10.1063/1.1744102), Section II.
- [J. W. Cahn, *On spinodal decomposition*, Acta Metallurgica 9(9) (1961), 795–801](https://doi.org/10.1016/0001-6160(61)90182-1), Section 1.
- [Q. Du and X. Feng, *The phase field method for geometric moving interfaces and their numerical approximations*, Handbook of Numerical Analysis, Vol. 21, Elsevier, 2020, pp. 425–508](https://doi.org/10.1016/bs.hna.2019.05.001), Section 2.
