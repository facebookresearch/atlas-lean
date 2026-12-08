# Paralinearization of the Dirichlet–Neumann operator and water-wave system

In terms of Alinhac's good unknown $U = \psi - T_B \eta$, the Dirichlet–Neumann operator paralinearizes to the first-order elliptic paradifferential operator $T_\lambda U$ up to transport and smooth remainders, symmetrizing the gravity water-wave system into a quasilinear dispersive equation of order $1/2$.

**Theorem (Alazard–Burq–Zuily).** Let $d \ge 1$, $s > 1 + d/2$, let $O \subseteq \mathbb{R}^d \times \mathbb{R}$ be a connected open fluid container, and let $(\eta, \psi)$ be a Zakharov–Craig–Sulem water-wave state with $(\eta, \psi) \in H^{s+1/2}(\mathbb{R}^d)^2$, $(V, B) \in H^s(\mathbb{R}^d)^2$, uniform strip separation $\Omega_h \subset \Omega_\eta$ ($h > 0$), and Rayleigh–Taylor coefficient $a(t, x) \ge c_0 > 0$. Define the principal symbol

$$
\lambda(x, \xi) := \sqrt{\left(1 + |\nabla_x \eta(x)|^2\right) |\xi|^2 - \left(\nabla_x \eta(x) \cdot \xi\right)^2}
$$

(which reduces to $|\xi|$ when $d = 1$ or when $\nabla_x \eta = 0$). Then:

1. **Paralinearization of the Dirichlet–Neumann operator:** In terms of Alinhac's good unknown $U = \psi - T_B \eta$,

$$
G(\eta)\psi = T_\lambda U - T_V \cdot \nabla_x \eta + R(\eta, \psi),
$$

where the remainder $R(\eta, \psi)$ gains strictly positive regularity relative to $T_\lambda U$ (belonging to $H^{s + 1/2 - \delta}(\mathbb{R}^d)$ for suitable $\delta > 0$).
2. **Paradifferential symmetrization of gravity water waves ($\sigma = 0$):** Introducing the symmetrizer $p := \sqrt{a / \lambda}$ and complex unknown $u := T_p \eta + \mathrm{i} U$ converts the Zakharov–Craig–Sulem gravity system into the diagonal order-$1/2$ dispersive paradifferential equation

$$
\partial_t u + T_V \cdot \nabla_x u + \mathrm{i} T_\gamma u = f, \qquad \gamma(x, \xi) := \sqrt{a(t, x) \, \lambda(x, \xi)},
$$

where the remainder $f$ is bounded in $H^s(\mathbb{R}^d)$ by the norms of $(\eta, \psi, V, B)$.

## Depends on

- [Bony paradifferential calculus and Alinhac's good unknown](bony-paradifferential-calculus-and-good-unknown.md)
- [Rayleigh–Taylor sign condition for gravity water waves](rayleigh-taylor-sign-condition-for-gravity-waves.md)

## Proof depends on

- [Bony paradifferential calculus and Alinhac's good unknown](bony-paradifferential-calculus-and-good-unknown.md)
- [Rayleigh–Taylor sign condition for gravity water waves](rayleigh-taylor-sign-condition-for-gravity-waves.md)

## Expansion

A complete expansion splits this theorem into: (1) flattening the fluid domain $\Omega_\eta$ to a strip and expressing the harmonic potential equation as a second-order elliptic PDE with rough coefficients; (2) factorization of the flattened elliptic operator into forward and backward paradifferential factors $(\partial_z - T_a)(\partial_z - T_A)$ up to smoothing remainders; (3) exact derivation of $G(\eta)\psi = T_\lambda U - T_V \cdot \nabla_x \eta + R$ from the elliptic factorization; and (4) symbolic symmetrization via $T_{\sqrt{a/\lambda}}$ yielding $\partial_t u + T_V \cdot \nabla_x u + \mathrm{i} T_\gamma u = f$.

## Sources

- T. Alazard, N. Burq, and C. Zuily, *On the Cauchy problem for gravity water waves*, Invent. Math. 198(1) (2014), 71–163, Sections 3–4, [DOI:10.1007/s00222-014-0498-z](https://doi.org/10.1007/s00222-014-0498-z).
- T. Alazard and G. Métivier, *Paralinearization of the Dirichlet to Neumann operator, and regularity of three-dimensional water waves*, Commun. Partial Differ. Equ. 34(12) (2009), 1632–1704, [DOI:10.1080/03605300903296744](https://doi.org/10.1080/03605300903296744).
