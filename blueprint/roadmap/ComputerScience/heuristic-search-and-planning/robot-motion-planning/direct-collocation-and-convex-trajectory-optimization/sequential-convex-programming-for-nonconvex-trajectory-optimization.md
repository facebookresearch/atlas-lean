# Sequential convex programming for nonconvex trajectory optimization

Sequential Convex Programming (SCP) solves nonconvex robotic trajectory optimization problems by iteratively linearizing dynamics and obstacle-avoidance constraints around the current iterate within an adaptive trust region and exact $\ell_1$ penalty, guaranteeing convergence of limit points to KKT stationary points of the penalized problem.

Consider a transcribed nonconvex trajectory optimization problem over $z \in \mathbb{R}^d$ (stacked states and controls) minimizing a smooth convex cost $J_0(z)$ subject to smooth nonconvex equality constraints $h(z) = 0$ (nonlinear dynamics defects) and inequality constraints $g(z) \le 0$ (obstacle clearance), together with convex constraints $z \in \mathcal{C}$. Introducing an exact $\ell_1$ penalty weight $\mu > 0$, define the penalized objective

$$
J_\mu(z) = J_0(z) + \mu\big(\|h(z)\|_1 + \|\max(0, g(z))\|_1\big).
$$

At iteration $k$ with iterate $z^{(k)}$ and trust-region radius $\Delta_k > 0$, **trust-region SCP** solves the convex subproblem minimizing the linearized $\ell_1$-penalized model

$$
\hat J_\mu(z; z^{(k)}) = J_0(z) + \mu\big(\|h(z^{(k)}) + Dh(z^{(k)})(z - z^{(k)})\|_1 + \|\max(0, g(z^{(k)}) + Dg(z^{(k)})(z - z^{(k)}))\|_1\big)
$$

over $z \in \mathcal{C}$ with $\|z - z^{(k)}\| \le \Delta_k$, accepting the step and updating $\Delta_k$ via the actual-to-predicted reduction ratio $\rho_k$.

**Theorem (SCP trust-region convergence).** Suppose $J_0, h, g$ are $C^1$ with Lipschitz derivatives on a compact convex feasible domain $\mathcal{C}$. Then:

1. **Subproblem feasibility and descent.** Every trust-region subproblem is feasible (containing $z^{(k)}$), and whenever $z^{(k)}$ is not already a Clarke/KKT stationary point of $J_\mu$, finitely many trust-region radius reductions yield an accepted step that strictly decreases $J_\mu$.

2. **Global subsequential convergence to stationary points.** Every accumulation point $z^\star$ of the accepted iterates $\{z^{(k)}\}$ is a stationary point of the penalized problem $\min_{z \in \mathcal{C}} J_\mu(z)$; if $z^\star$ is feasible for $(h(z^\star) = 0, g(z^\star) \le 0)$ and satisfies the linear independence constraint qualification (LICQ), then $z^\star$ is a KKT stationary point of the original nonconvex trajectory optimization problem.

## Expansion

A modular breakdown requires separate pages for:

1. **Exactness of the $\ell_1$ penalty function.** Prove that for any strict local minimizer $z^\star$ of the original NLP satisfying LICQ and second-order sufficient conditions with Lagrange multipliers $(\lambda^\star, \nu^\star)$, taking $\mu > \max(\|\lambda^\star\|_\infty, \|\nu^\star\|_\infty)$ makes $z^\star$ a local minimizer of $J_\mu$ (and conversely any feasible stationary point of $J_\mu$ under LICQ is a KKT point of the NLP).

2. **Trust-region Cauchy decrease and ratio acceptance.** Bound the linearization error $|J_\mu(z) - \hat J_\mu(z; z^{(k)})| = O(\|z - z^{(k)}\|^2)$ to show that when $z^{(k)}$ is non-stationary, shrinking $\Delta_k$ eventually achieves acceptance ratio $\rho_k \ge \rho_{\min} > 0$.

3. **Global subsequential stationarity.** Combine the telescoping descent $\sum_k (J_\mu(z^{(k)}) - J_\mu(z^{(k+1)})) < \infty$ with compactness of $\mathcal{C}$ to prove that every accumulation point is stationary for $J_\mu$, and feasible accumulation points under LICQ are KKT points of the original problem (Mao–Szmuk–Açıkmeşe 2016; Bonalli et al. 2019).

## Depends on

- [Trapezoidal and Hermite–Simpson direct collocation](trapezoidal-and-hermite-simpson-direct-collocation.md)
- [Karush–Kuhn–Tucker conditions for convex optimization](../../../../Analysis/convex-analysis-and-variations/first-order-conditions-for-convexity/karush-kuhn-tucker-mixed.md)

## Proof depends on

- [Trapezoidal and Hermite–Simpson direct collocation](trapezoidal-and-hermite-simpson-direct-collocation.md)
- [Karush–Kuhn–Tucker conditions for convex optimization](../../../../Analysis/convex-analysis-and-variations/first-order-conditions-for-convexity/karush-kuhn-tucker-mixed.md)

## Sources

- Y. Mao, M. Szmuk, and B. Açıkmeşe, *Successive Convexification of Non-Convex Optimal Control Problems and Its Convergence Properties*, Proceedings of the 2016 IEEE 55th Conference on Decision and Control (CDC), 3636–3641, [doi:10.1109/cdc.2016.7798816](https://doi.org/10.1109/cdc.2016.7798816), successive convexification and trust-region convergence analysis.
- R. Bonalli, A. Cauligi, A. Bylard, and M. Pavone, *GuSTO: Guaranteed Sequential Trajectory Optimization via Sequential Convex Programming*, Proceedings of the 2019 International Conference on Robotics and Automation (ICRA), 6741–6747, [doi:10.1109/ICRA.2019.8794205](https://doi.org/10.1109/ICRA.2019.8794205), GuSTO guaranteed sequential convex programming for trajectory optimization.
