# Minimum-snap and minimum-jerk polynomial trajectories

Multi-segment polynomial waypoint planning that minimizes the integrated squared $r$-th derivative $\int_0^T \|y^{(r)}(t)\|_2^2\,dt$ (jerk for $r = 3$, snap for $r = 4$) is a convex quadratic program.

Fix an integer derivative order $r \ge 1$ ($r = 2$ minimum acceleration, $r = 3$ minimum jerk, $r = 4$ minimum snap), horizon $T > 0$, and endpoint derivatives $y^{(k)}(0) = a_k$, $y^{(k)}(T) = b_k \in \mathbb{R}^m$ for $0 \le k \le r - 1$. Define the smoothness energy

$$
J_r(y) = \int_0^T \big\|y^{(r)}(t)\big\|_2^2\,dt.
$$

**Multi-waypoint convex QP.** Given $M \ge 1$ consecutive segments on $0 = t_0 < t_1 < \dots < t_M = T$ parameterized by piecewise polynomials of degree $N \ge 2r - 1$ with stacked coefficient vector $c \in \mathbb{R}^{m M(N+1)}$, the total objective $J_r(y) = c^\top H c$ is a convex quadratic form with symmetric positive-semidefinite Hessian $H \succeq 0$, while waypoint positions, the endpoint derivatives $y_1^{(k)}(0) = a_k$ and $y_M^{(k)}(T) = b_k$, sampled corridor box constraints, and $C^{r-1}$ junction continuity are linear constraints $A c = b$, $G c \le h$.

**Proof.** Each $y_j^{(r)}(t)$ is linear in the polynomial coefficients of segment $j$, making its $L^2$-squared norm a positive-semidefinite quadratic form in $c$.

## Depends on

None.

## Proof depends on

None.

## Background

- [Flat-output spline reduction of kinodynamic planning](../kinodynamic-and-flatness-planning/flat-output-spline-reduction-of-kinodynamic-planning.md): quadrotor planning in flat outputs reduces to such polynomial splines.
- [Differential flatness of unicycle, car, and quadrotor systems](../kinodynamic-and-flatness-planning/differential-flatness-of-unicycle-car-and-quadrotor-systems.md): quadrotor body torque depends on $p^{(4)}$ (snap), motivating minimum-snap ($r = 4$) flat-output planning.
- [Cubic time scaling of a straight-line joint path](../trajectory-generation-and-time-scaling/cubic-time-scaling-of-a-straight-line-joint-path.md): degree-3 ($r = 2$) scalar joint-path special case.

## Sources

- D. Mellinger and V. Kumar, *Minimum Snap Trajectory Generation and Control for Quadrotors*, Proceedings of the 2011 IEEE International Conference on Robotics and Automation (ICRA), 2520–2525, [doi:10.1109/ICRA.2011.5980409](https://doi.org/10.1109/ICRA.2011.5980409), minimum-snap polynomial trajectories and multi-segment convex QP formulation.
