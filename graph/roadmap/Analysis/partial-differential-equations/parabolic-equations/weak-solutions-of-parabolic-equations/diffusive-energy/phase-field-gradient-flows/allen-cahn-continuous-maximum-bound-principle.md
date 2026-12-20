# Continuous maximum bound principle for the Allen–Cahn equation

Every mild or classical solution of the Allen–Cahn equation $u_t = \varepsilon^2 \Delta u + f(u)$ with $f(\beta) \le 0 \le f(-\beta)$ under homogeneous Neumann, periodic, or bounded Dirichlet conditions preserves the pointwise bound $|u(x, t)| \le \beta$ for all $t \ge 0$ whenever $|u_0(x)| \le \beta$.

Let $d \ge 1$, let $\Omega \subset \mathbb{R}^d$ be a bounded smooth open domain (or the periodic torus $\mathbb{T}^d$), let $\varepsilon > 0$, let $T > 0$, and let $\beta > 0$. Let $f \in C^1(\mathbb{R})$ satisfy the inward-pointing sign condition

$$
f(\beta) \le 0 \le f(-\beta)
$$

(for the quartic Allen–Cahn nonlinearity $f(u) = u - u^3$, $\beta = 1$ with $f(1) = f(-1) = 0$). Let $u \in C([0, T]; C(\overline{\Omega}))$ be a mild solution of

$$
u_t = \varepsilon^2 \Delta u + f(u) \qquad \text{in } \Omega \times (0, T]
$$

(for instance, a classical $C^{2,1}$ interior solution that is $C^{1,0}$ up to $\partial\Omega \times (0, T]$ and continuous on $\overline{\Omega} \times [0, T]$) subject to homogeneous Neumann boundary conditions $\partial_\nu u = 0$ on $\partial\Omega$, periodic boundary conditions on $\mathbb{T}^d$, or Dirichlet boundary conditions $u = g$ on $\partial\Omega$ satisfying $|g| \le \beta$.

If the initial datum satisfies $\|u_0\|_{L^\infty(\Omega)} \le \beta$, then for every $t \in [0, T]$,

$$
\|u(\cdot, t)\|_{L^\infty(\Omega)} \le \beta.
$$

In particular, for the quartic Allen–Cahn equation $u_t = \varepsilon^2 \Delta u + u - u^3$, $|u_0(x)| \le 1$ on $\overline{\Omega}$ implies $|u(x, t)| \le 1$ for all $(x, t) \in \overline{\Omega} \times [0, T]$. (By contrast, the fourth-order Cahn–Hilliard equation does not satisfy a maximum bound principle.)

## Depends on

- [Ginzburg–Landau free energy and phase-field gradient flows](ginzburg-landau-free-energy-and-phase-field-flows.md)
- [Weak maximum principle for parabolic operators](../../parabolic-galerkin-regularity-and-semigroups/weak-maximum-principle-for-parabolic-operators.md)

## Proof depends on

- [Ginzburg–Landau free energy and phase-field gradient flows](ginzburg-landau-free-energy-and-phase-field-flows.md)
- [Weak maximum principle for parabolic operators](../../parabolic-galerkin-regularity-and-semigroups/weak-maximum-principle-for-parabolic-operators.md)

## Sources

- [Q. Du, L. Ju, X. Li and Z. Qiao, *Maximum Bound Principles for a Class of Semilinear Parabolic Equations and Exponential Time-Differencing Schemes*, SIAM Review 63(2) (2021), 317–359](https://doi.org/10.1137/19m1243750), Section 2.1, Theorem 2.3 and Section 2.4.
- [Q. Du and X. Feng, *The phase field method for geometric moving interfaces and their numerical approximations*, Handbook of Numerical Analysis, Vol. 21, Elsevier, 2020, pp. 425–508](https://doi.org/10.1016/bs.hna.2019.05.001), Section 2.2.
