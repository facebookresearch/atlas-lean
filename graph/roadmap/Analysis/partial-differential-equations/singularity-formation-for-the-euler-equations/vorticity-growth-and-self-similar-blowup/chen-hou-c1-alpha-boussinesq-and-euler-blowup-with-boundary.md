# Chen–Hou finite-time C^{1,alpha} blow-up for 2D Boussinesq and 3D Euler with boundary

For sufficiently small Hölder exponent $\alpha > 0$, finite-energy $C^{1,\alpha}$ velocity fields with solid boundary develop a focusing asymptotically self-similar finite-time singularity for the 2D Boussinesq equations on the upper half-plane, and a finite-time singularity for the 3D axisymmetric Euler equations with swirl in a cylinder.

**Theorem (Chen–Hou, Theorems 1.1 and 1.2).** There exists $\alpha_0 > 0$ such that for every $0 < \alpha < \alpha_0$:

1. **2D Boussinesq on the upper half-plane (Theorem 1.1):** There exist compactly supported initial data $\omega_0 \in C_c^\alpha(\mathbb{R}_+^2)$ and $\theta_0 \in C_c^{1,\alpha}(\mathbb{R}_+^2)$ (yielding a $C^{1,\alpha}$ velocity field with finite energy) such that the unique local solution of the inviscid 2D Boussinesq equations on $\mathbb{R}_+^2$ develops a focusing asymptotically self-similar singularity in finite time, with self-similar profile $(\omega_\infty, \theta_\infty)$ satisfying $\omega_\infty, \nabla\theta_\infty \in C^{\alpha/40}$.
2. **3D axisymmetric Euler with swirl in a cylinder (Theorem 1.2 and 2023 Correction):** On the periodic cylinder $D = \{(r, z) : r \in [0, 1], \; z \in \mathbb{T}\}$ ($\mathbb{T} = \mathbb{R}/(2\mathbb{Z})$) with solid boundary $r = 1$, there exist initial data $\omega^\theta_0 \in C^\alpha(D)$ and $u^\theta_0 \in C^{1,\alpha}(D)$ supported away from the axis $r = 0$ (with $u^\theta_0 \ge 0$ even in $z$, $\omega^\theta_0$ odd in $z$, and finite-energy $C^{1,\alpha}$ velocity field per period) such that the unique local solution of the 3D axisymmetric incompressible Euler equations develops a singularity in finite time.

## Depends on

- [Two-dimensional Boussinesq and three-dimensional axisymmetric Euler analogy](two-dimensional-boussinesq-axisymmetric-euler-analogy.md)

## Proof depends on

- [Two-dimensional Boussinesq and three-dimensional axisymmetric Euler analogy](two-dimensional-boussinesq-axisymmetric-euler-analogy.md)

## Expansion

A complete expansion splits the Chen–Hou (2021) proof into: (1) dynamic rescaling reformulation of 2D Boussinesq in $\mathbb{R}_+^2$ with normalization conditions pinning $(c_l, c_\omega)$ and $c_\theta = 2 c_\omega + c_l$; (2) explicit asymptotic construction of the approximate self-similar profile $(\bar{\omega}, \bar{\theta})$ as $\alpha \to 0^+$ matching the leading angular Biot–Savart operator; (3) weighted $L^2$ and $H^k$ linear stability estimates for the linearized rescaled operator via singular weights and sharp Hardy-type inequalities; (4) nonlinear stability closure and convergence to a self-similar profile for 2D Boussinesq; and (5) localization away from $r = 0$ on the cylinder $D$ yielding finite-time blow-up for 3D axisymmetric Euler with swirl.

## Sources

- J. Chen and T. Y. Hou, *Finite time blowup of 2D Boussinesq and 3D Euler equations with $C^{1,\alpha}$ velocity and boundary*, Commun. Math. Phys. 383(3) (2021), 1559–1667, Theorems 1.1 and 1.2, [DOI:10.1007/s00220-021-04067-1](https://doi.org/10.1007/s00220-021-04067-1) (author copy: [arXiv:1910.00173v4](https://arxiv.org/abs/1910.00173v4)) (Correction: Commun. Math. Phys. 397 (2023), [DOI:10.1007/s00220-022-04548-x](https://doi.org/10.1007/s00220-022-04548-x)).
