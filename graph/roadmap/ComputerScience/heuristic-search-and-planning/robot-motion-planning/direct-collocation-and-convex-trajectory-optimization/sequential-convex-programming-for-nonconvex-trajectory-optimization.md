# Sequential convex programming for nonconvex trajectory optimization

Sequential Convex Programming (SCP) solves trajectory optimization problems whose only nonconvexity is the dynamics by iteratively linearizing the dynamics around the current iterate within an adaptive trust region and an exact $\ell_1$ penalty on the dynamics. When the trust radius is reset to at least a fixed positive value after every accepted step, limit points are stationary points of the penalized problem.

Consider a transcribed nonconvex trajectory optimization problem over $z \in \mathbb{R}^d$ (stacked states and controls) minimizing a smooth convex cost $J_0(z)$ subject to smooth nonconvex equality constraints $h(z) = 0$ (nonlinear dynamics defects), together with convex constraints $z \in \mathcal{C}$ (convex compact state and control sets). Introducing an exact $\ell_1$ penalty weight $\mu > 0$, define the penalized objective

$$
J_\mu(z) = J_0(z) + \mu\,\|h(z)\|_1.
$$

At iteration $k$ with iterate $z^{(k)}$ and trust-region radius $\Delta_k > 0$, **trust-region SCP** solves the convex subproblem minimizing the linearized $\ell_1$-penalized model

$$
\hat J_\mu(z; z^{(k)}) = J_0(z) + \mu\,\|h(z^{(k)}) + Dh(z^{(k)})(z - z^{(k)})\|_1
$$

over $z \in \mathcal{C}$ with $\|z - z^{(k)}\| \le \Delta_k$. Start at a point $z^{(0)} \in \mathcal{C}$. Fix $\rho_{\min}, \beta \in (0, 1)$ and $\Delta_{\min} > 0$, and let $\rho_k$ be the ratio of the actual decrease of $J_\mu$ to the decrease predicted by the model. The method stops when the predicted decrease is zero. A step is accepted when $\rho_k \ge \rho_{\min}$; otherwise the subproblem is solved again at the same $z^{(k)}$ with the radius multiplied by $\beta$. After an accepted step the next radius is at least $\Delta_{\min}$, as in the algorithm of Mao, Szmuk and Açıkmeşe.

**Theorem (SCP trust-region convergence).** Suppose $J_0$ and $h$ are $C^1$ with Lipschitz derivatives on a compact convex feasible domain $\mathcal{C}$. Then:

1. **Subproblem feasibility and descent.** Every trust-region subproblem is feasible (containing $z^{(k)}$), and whenever $z^{(k)}$ is not already a Clarke/KKT stationary point of $J_\mu$, finitely many trust-region radius reductions yield an accepted step that strictly decreases $J_\mu$.

2. **Global subsequential convergence to stationary points.** If the method stops, its last iterate is a stationary point $z^\star$ of the penalized problem $\min_{z \in \mathcal{C}} J_\mu(z)$. Otherwise every accumulation point $z^\star$ of the accepted iterates $\{z^{(k)}\}$ is one. If $z^\star$ is feasible ($h(z^\star) = 0$) and satisfies the linear independence constraint qualification (LICQ), then $z^\star$ is a KKT stationary point of the original nonconvex trajectory optimization problem.

Part 2 needs the lower bound $\Delta_{\min}$. Without $h$, take $J_0(z) = z^2$ on $\mathcal{C} = [0, 2]$, $z^{(0)} = 1$ and $\Delta_k = 2^{-k-2}$. The model is exact, so every step has ratio $1$, but the iterates tend to $\tfrac12$, which is not stationary.

Mao, Szmuk and Açıkmeşe (2016, Section III, Theorems 2 and 4) prove exactness of the penalty and subsequential stationarity in this setting, where the dynamics are the only nonconvex constraints; problems with nonconvex inequality constraints such as obstacle clearance are outside the theorem.

## Expansion

1. **Exactness of the $\ell_1$ penalty.** Prove that if $z^\star$ is a strict local minimizer of the original nonlinear program satisfying LICQ and second-order sufficient conditions, with equality multipliers $\lambda^\star$, then $\mu>\|\lambda^\star\|_\infty$ makes $z^\star$ a local minimizer of $J_\mu$ on $\mathcal C$. The [feasible-point multiplier correspondence](scp-feasible-penalty-stationarity.md) gives the converse stationarity transfer in normal-cone form, and hence the original KKT equations for a smooth inequality representation under LICQ. It does not prove local-minimum preservation.

2. **Quadratic model error and acceptance.** Establish the bound $|J_\mu(z)-\hat J_\mu(z;z^{(k)})|=O(\|z-z^{(k)}\|^2)$ from the Lipschitz derivative assumption. The [small-radius lemma](scp-uniform-small-radius-acceptance.md) already supplies a linear lower bound on predicted decrease and a ratio at least $\rho_{\min}$ for sufficiently small radii, for any $0<\rho_{\min}<1$. At a nonstationary iterate, retries that contract the radius by a fixed factor in $(0,1)$ upon rejection therefore reach an accepted strict decrease after finitely many contractions.

3. **Global subsequential stationarity.** Use compactness of $\mathcal C$ to obtain accumulation points and a lower bound on $J_\mu$. At a putative nonstationary accumulation point, use the lower bound $\Delta_{\min}$ on the radius after an accepted step, the factor $\beta$ at the same base on rejection, and the small-radius lemma to bound the accepted radii away from zero along the subsequence. Use the [zero-prediction test](scp-zero-prediction-stationarity.md) and a fixed feasible comparison point to bound accepted decreases below by a positive constant along a tail of that subsequence. This contradicts the finite telescoping sum $\sum_k(J_\mu(z^{(k)})-J_\mu(z^{(k+1)}))<\infty$. Apply the feasible-point multiplier correspondence from item 1 to obtain KKT stationarity at feasible accumulation points under LICQ. This argument concerns the transcribed problem whose only nonconvex constraints are the dynamics; it does not cover nonconvex inequalities such as obstacle clearance. GuSTO's continuous-time subsequential convergence to a Pontryagin extremal is a distinct result.

## Depends on


- [Trapezoidal and Hermite–Simpson direct collocation](trapezoidal-and-hermite-simpson-direct-collocation.md)
- [Karush–Kuhn–Tucker conditions with mixed constraints under LICQ](../../../../Analysis/convex-analysis-and-variations/optimality-conditions-duality-and-subdifferentials/first-order-conditions-for-convexity/karush-kuhn-tucker-mixed.md)
- [Constrained Clarke stationarity for an ℓ₁ dynamics penalty](scp-penalty-clarke-stationarity.md)

## Proof depends on


- [Trapezoidal and Hermite–Simpson direct collocation](trapezoidal-and-hermite-simpson-direct-collocation.md)
- [Karush–Kuhn–Tucker conditions with mixed constraints under LICQ](../../../../Analysis/convex-analysis-and-variations/optimality-conditions-duality-and-subdifferentials/first-order-conditions-for-convexity/karush-kuhn-tucker-mixed.md)
- [Multiplier correspondence at a feasible point of the ℓ₁-penalized problem](scp-feasible-penalty-stationarity.md)
- [Zero predicted reduction implies penalized SCP stationarity](scp-zero-prediction-stationarity.md)
- [Uniform small-radius acceptance near a nonstationary SCP point](scp-uniform-small-radius-acceptance.md)

## Sources

- Y. Mao, M. Szmuk, and B. Açıkmeşe, *Successive Convexification of Non-Convex Optimal Control Problems and Its Convergence Properties*, Proceedings of the 2016 IEEE 55th Conference on Decision and Control (CDC), 3636–3641, [doi:10.1109/cdc.2016.7798816](https://doi.org/10.1109/cdc.2016.7798816), arXiv:1608.05133, Section III, Theorems 2 and 4: successive convexification and trust-region convergence analysis.
- R. Bonalli, A. Cauligi, A. Bylard, and M. Pavone, *GuSTO: Guaranteed Sequential Trajectory Optimization via Sequential Convex Programming*, Proceedings of the 2019 International Conference on Robotics and Automation (ICRA), 6741–6747, [doi:10.1109/ICRA.2019.8794205](https://doi.org/10.1109/ICRA.2019.8794205), GuSTO guaranteed sequential convex programming for trajectory optimization.
