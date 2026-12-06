# Minimum-snap and minimum-jerk polynomial trajectories

Among all $C^{2r}$ curves $y : [0, T] \to \mathbb{R}^m$ matching prescribed derivatives of orders $0, \dots, r - 1$ at $t = 0$ and $t = T$, the unique minimizer of the integrated squared $r$-th derivative $\int_0^T \|y^{(r)}(t)\|_2^2\,dt$ (jerk for $r = 3$, snap for $r = 4$) is the unique polynomial of degree at most $2r - 1$, and multi-segment waypoint planning is a convex QP.

Fix an integer derivative order $r \ge 1$ ($r = 2$ minimum acceleration, $r = 3$ minimum jerk, $r = 4$ minimum snap), horizon $T > 0$, and endpoint derivatives $y^{(k)}(0) = a_k$, $y^{(k)}(T) = b_k \in \mathbb{R}^m$ for $0 \le k \le r - 1$. Define the smoothness energy

$$
J_r(y) = \int_0^T \big\|y^{(r)}(t)\big\|_2^2\,dt.
$$

1. **Single-segment optimality (degree $2r - 1$ polynomial).** Among all $C^{2r}$ curves $y : [0, T] \to \mathbb{R}^m$ satisfying the boundary conditions $y^{(k)}(0) = a_k$, $y^{(k)}(T) = b_k$ ($0 \le k \le r - 1$), the unique global minimizer of $J_r(y)$ is the unique polynomial $y^\star$ of componentwise degree at most $2r - 1$ satisfying the Euler–Poisson equation $(y^\star)^{(2r)}(t) \equiv 0$ (degree $5$ for minimum jerk, degree $7$ for minimum snap).

2. **Multi-waypoint convex QP.** Given $M \ge 1$ consecutive segments on $0 = t_0 < t_1 < \dots < t_M = T$ parameterized by piecewise polynomials of degree $N \ge 2r - 1$ with stacked coefficient vector $c \in \mathbb{R}^{m M(N+1)}$, the total objective $J_r(y) = c^\top H c$ is a convex quadratic form with symmetric positive-semidefinite Hessian $H \succeq 0$, while waypoint positions, sampled corridor box constraints, and $C^{r-1}$ junction continuity are linear constraints $A c = b$, $G c \le h$.

**Proof.** Let $y^\star$ be the unique degree-$(2r - 1)$ Hermite polynomial satisfying the boundary conditions (so $(y^\star)^{(2r)} \equiv 0$), and let $y = y^\star + \eta$ be any other admissible $C^{2r}$ curve, so $\eta^{(k)}(0) = \eta^{(k)}(T) = 0$ for $0 \le k \le r - 1$. Expanding

$$
J_r(y^\star + \eta) = J_r(y^\star) + 2\int_0^T \langle (y^\star)^{(r)}, \eta^{(r)} \rangle\,dt + J_r(\eta)
$$

and integrating the cross term by parts $r$ times gives $(-1)^r \int_0^T \langle (y^\star)^{(2r)}, \eta \rangle\,dt = 0$ because all boundary terms vanish and $(y^\star)^{(2r)} \equiv 0$. Hence $J_r(y^\star + \eta) = J_r(y^\star) + J_r(\eta) \ge J_r(y^\star)$, with equality iff $\eta^{(r)} \equiv 0$, which together with $\eta^{(k)}(0) = 0$ ($k < r$) forces $\eta \equiv 0$. Part 2 holds because $y_j^{(r)}(t)$ is linear in the polynomial coefficients of segment $j$, making its $L^2$-squared norm a positive-semidefinite quadratic form in $c$.

## Depends on

- [Flat-output spline reduction of kinodynamic planning](../kinodynamic-and-flatness-planning/flat-output-spline-reduction-of-kinodynamic-planning.md)

## Proof depends on

- [Flat-output spline reduction of kinodynamic planning](../kinodynamic-and-flatness-planning/flat-output-spline-reduction-of-kinodynamic-planning.md)

## Background

- [Differential flatness of unicycle, car, and quadrotor systems](../kinodynamic-and-flatness-planning/differential-flatness-of-unicycle-car-and-quadrotor-systems.md): quadrotor body torque depends on $p^{(4)}$ (snap), motivating minimum-snap ($r = 4$) flat-output planning.
- [Cubic time scaling of a straight-line joint path](../trajectory-generation-and-time-scaling/cubic-time-scaling-of-a-straight-line-joint-path.md): degree-3 ($r = 2$) scalar joint-path special case.

## Sources

- D. Mellinger and V. Kumar, *Minimum Snap Trajectory Generation and Control for Quadrotors*, Proceedings of the 2011 IEEE International Conference on Robotics and Automation (ICRA), 2520–2525, [doi:10.1109/ICRA.2011.5980409](https://doi.org/10.1109/ICRA.2011.5980409), minimum-snap polynomial trajectories and multi-segment convex QP formulation.
