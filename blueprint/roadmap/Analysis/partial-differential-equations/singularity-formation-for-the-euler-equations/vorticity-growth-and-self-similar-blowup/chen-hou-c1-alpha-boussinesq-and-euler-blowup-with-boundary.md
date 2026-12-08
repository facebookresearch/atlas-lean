# Chen–Hou finite-time C^{1,alpha} blow-up for 2D Boussinesq and 3D Euler with boundary

For sufficiently small Hölder exponent $\alpha > 0$, there exist $C^{1,\alpha}$ velocity fields with compactly supported $C^\alpha$ vorticity and finite energy that develop an asymptotically self-similar finite-time singularity at the solid boundary for both the 2D Boussinesq and 3D axisymmetric Euler equations with swirl.

**Theorem (Chen–Hou).** Consider either:
- the inviscid 2D Boussinesq equations on the upper half-plane $\mathbb{R}_+^2 = \{(x_1, x_2) : x_2 \ge 0\}$ with impermeable boundary $u_2|_{x_2 = 0} = 0$, or
- the 3D axisymmetric incompressible Euler equations with swirl in the solid cylinder $D = \{(r, z) : 0 \le r \le 1, \; z \in \mathbb{T}\}$ with impermeable boundary $u^r|_{r = 1} = 0$.

There exists $\alpha_0 > 0$ such that for every $0 < \alpha < \alpha_0$, there exist finite-energy initial data with $C^{1,\alpha}$ velocity (and compactly supported $C^\alpha$ vorticity and $C^{1,\alpha}$ density or swirl) whose unique local strong solution forms an asymptotically self-similar singularity on the boundary in finite time $T_* \in (0, \infty)$, satisfying

$$
\int_0^{T_*} \|\omega(t)\|_{L^\infty} \, dt = +\infty.
$$

## Depends on

- [Two-dimensional Boussinesq and three-dimensional axisymmetric Euler analogy](two-dimensional-boussinesq-axisymmetric-euler-analogy.md)

## Proof depends on

- [Two-dimensional Boussinesq and three-dimensional axisymmetric Euler analogy](two-dimensional-boussinesq-axisymmetric-euler-analogy.md)

## Expansion

A complete expansion splits the Chen–Hou (2021) proof into: (1) dynamic rescaling reformulation of 2D Boussinesq in $\mathbb{R}_+^2$ with normalization conditions pinning $(c_l, c_\omega)$ and $c_\theta = 2 c_\omega + c_l$; (2) explicit asymptotic construction of the approximate self-similar profile $(\bar{\omega}, \bar{\theta})$ as $\alpha \to 0^+$ matching the leading angular Biot–Savart operator; (3) weighted $L^2$ and $H^k$ linear stability (coercivity) estimates for the linearized rescaled operator via singular weights and sharp Hardy-type inequalities; (4) nonlinear stability closure and bootstrap to finite-time blow-up; and (5) extension from 2D Boussinesq to 3D axisymmetric Euler with swirl localized near the cylinder boundary $r = 1$.

## Sources

- J. Chen and T. Y. Hou, *Finite time blowup of 2D Boussinesq and 3D Euler equations with $C^{1,\alpha}$ velocity and boundary*, Commun. Math. Phys. 383(3) (2021), 1559–1667, Theorems 1–2, [DOI:10.1007/s00220-021-04067-1](https://doi.org/10.1007/s00220-021-04067-1) (Correction: Commun. Math. Phys. 397 (2023), [DOI:10.1007/s00220-022-04548-x](https://doi.org/10.1007/s00220-022-04548-x)).
