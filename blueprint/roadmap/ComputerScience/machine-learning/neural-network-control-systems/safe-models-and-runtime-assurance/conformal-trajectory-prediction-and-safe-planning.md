# Joint-horizon conformal trajectory regions for safe planning

Calibrating a weighted maximum-over-time nonconformity score on $n$ exchangeable trajectory rollouts certifies simultaneous error balls $\|y_t - \hat{y}_t\| \le r_t$ across an entire horizon $t = 1, \dots, H$ with probability at least $1 - \alpha$.

Let $H \ge 1$, $n \ge 1$, and $\alpha \in (0, 1)$, and let $(Y^{(1)}, \hat{Y}^{(1)}), \dots, (Y^{(n+1)}, \hat{Y}^{(n+1)})$ be exchangeable pairs of trajectories $Y^{(i)} \in (\mathbb{R}^d)^H$ and corresponding fixed-model predictions $\hat{Y}^{(i)} = (\hat{y}^{(i)}_1, \dots, \hat{y}^{(i)}_H)$. Fix strictly positive per-step normalization constants $\sigma_1, \dots, \sigma_H > 0$, and define the **trajectory nonconformity score**

$$
R^{(i)} = \max_{1 \le t \le H} \frac{\|y^{(i)}_t - \hat{y}^{(i)}_t\|_2}{\sigma_t}, \qquad i \in \{1, \dots, n + 1\}.
$$

Let $q_{1 - \alpha}$ be the $\lceil (1 - \alpha)(n + 1) \rceil$-th smallest value among $R^{(1)}, \dots, R^{(n)}$ (taking $+\infty$ when $\lceil (1 - \alpha)(n + 1) \rceil > n$), and set $r_t = \sigma_t q_{1 - \alpha}$ for each $t \in \{1, \dots, H\}$.

Then:

1. **Simultaneous horizon coverage.** $\Pr\bigl(\|y^{(n+1)}_t - \hat{y}^{(n+1)}_t\|_2 \le r_t \text{ for all } t \in \{1, \dots, H\}\bigr) \ge 1 - \alpha$.

2. **Safe planning transfer.** If a controller commits to an open-loop plan $(x_1, \dots, x_H)$ (independent of the unobserved test realization $Y^{(n+1)}$ given $\hat{Y}^{(n+1)}$ and the calibration data) satisfying a safety margin $c(x_t, \hat{y}^{(n+1)}_t) \ge r_t$ where $c$ is $1$-Lipschitz in its second argument at every step $t \in \{1, \dots, H\}$ (for example, obstacle clearance $\|x_t - \hat{y}^{(n+1)}_t\|_2 \ge d_{\mathrm{safe}} + r_t$), then the true safety constraint $c(x_t, y^{(n+1)}_t) \ge 0$ holds simultaneously for all $t \in \{1, \dots, H\}$ with probability at least $1 - \alpha$.

**Proof.** The event $\{\forall t \in \{1, \dots, H\},\; \|y^{(n+1)}_t - \hat{y}^{(n+1)}_t\|_2 \le \sigma_t q_{1 - \alpha}\}$ is identical to $\{R^{(n+1)} \le q_{1 - \alpha}\}$, which has probability at least $1 - \alpha$ by split conformal coverage on the exchangeable scalar scores $R^{(1)}, \dots, R^{(n+1)}$. On this event, $1$-Lipschitzness of $c$ implies $c(x_t, y^{(n+1)}_t) \ge c(x_t, \hat{y}^{(n+1)}_t) - \|y^{(n+1)}_t - \hat{y}^{(n+1)}_t\|_2 \ge 0$ for all $t$.

## Depends on

- [Split conformal coverage](../../../../Probability/hypothesis-testing/split-conformal-prediction/of-real-one-sub-le-measure-coe-le-split.md)

## Proof depends on

- [Split conformal coverage](../../../../Probability/hypothesis-testing/split-conformal-prediction/of-real-one-sub-le-measure-coe-le-split.md)

## Sources

- M. Cleaveland, I. Lee, G. J. Pappas, and L. Lindemann, *Conformal prediction regions for time series using linear complementarity programming*, Proceedings of the AAAI Conference on Artificial Intelligence 38(19) (2024), 20984–20992, Section 3 (weighted maximum-over-time score). <https://doi.org/10.1609/aaai.v38i19.30089>
- L. Lindemann, M. Cleaveland, G. Shim, and G. J. Pappas, *Safe planning in dynamic environments using conformal prediction*, IEEE Robotics and Automation Letters 8(8) (2023), 5116–5123, Theorem 1 and Proposition 1 (conformal safe planning transfer). <https://doi.org/10.1109/LRA.2023.3292071>
