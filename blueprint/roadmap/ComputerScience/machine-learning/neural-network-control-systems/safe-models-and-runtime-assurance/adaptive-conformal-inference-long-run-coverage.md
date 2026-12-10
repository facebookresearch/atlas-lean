# Long-run coverage guarantee of adaptive conformal inference under arbitrary shift

Updating the miscoverage level online via $\alpha_{t+1} = \alpha_t + \gamma(\alpha - \mathrm{err}_t)$ guarantees deterministic long-run empirical coverage converging to $1 - \alpha$ at rate $O(1 / (\gamma T))$ for any adversarial sequence of observations.

Let $\alpha \in (0, 1)$, let $\gamma > 0$ be a step size, and let $\alpha_1 \in [0, 1]$. At each round $t = 1, 2, \dots, T$, an online conformal predictor forms a prediction set $\hat{C}_t(\alpha_t)$ satisfying the boundary conventions that $\hat{C}_t(\alpha_t)$ covers every outcome ($\mathrm{err}_t = 0$) whenever $\alpha_t \le 0$ and is empty ($\mathrm{err}_t = 1$) whenever $\alpha_t \ge 1$, where $\mathrm{err}_t = \mathbf{1}_{Y_t \notin \hat{C}_t(\alpha_t)} \in \{0, 1\}$. Update the nominal level by **Adaptive Conformal Inference (ACI)**:

$$
\alpha_{t+1} = \alpha_t + \gamma (\alpha - \mathrm{err}_t).
$$

Then for every deterministic sequence of data points $(X_1, Y_1), \dots, (X_T, Y_T)$ (with no distributional or exchangeability assumptions whatsoever) and every $T \ge 1$:

1. **Bounded iterates.** $\alpha_t \in [-\gamma, 1 + \gamma]$ for all $t \ge 1$.

2. **Finite-horizon empirical coverage bound.**

$$
\left|\frac{1}{T} \sum_{t=1}^{T} \mathrm{err}_t - \alpha\right| \le \frac{\max(\alpha_1, 1 - \alpha_1) + \gamma}{\gamma T}.
$$

In particular, $\lim_{T \to \infty} \frac{1}{T} \sum_{t=1}^T \mathrm{err}_t = \alpha$.

**Proof.** By induction, $\alpha_t \in [-\gamma, 1 + \gamma]$: if $\alpha_t \le 0$, then $\mathrm{err}_t = 0$ and $\alpha_{t+1} = \alpha_t + \gamma\alpha \in [-\gamma, \gamma] \subseteq [-\gamma, 1 + \gamma]$; if $\alpha_t \ge 1$, then $\mathrm{err}_t = 1$ and $\alpha_{t+1} = \alpha_t + \gamma(\alpha - 1) \in [1 - \gamma, 1 + \gamma] \subseteq [-\gamma, 1 + \gamma]$ (since $1 - \gamma > -\gamma$); if $\alpha_t \in (0, 1)$, then $\alpha - \mathrm{err}_t \in [-1, 1]$ keeps $\alpha_{t+1} \in (-\gamma, 1 + \gamma)$. Summing $\alpha_{t+1} - \alpha_t = \gamma(\alpha - \mathrm{err}_t)$ from $t = 1$ to $T$ yields $|\sum_{t=1}^T (\mathrm{err}_t - \alpha)| = |\alpha_{T+1} - \alpha_1| / \gamma \le (\max(\alpha_1, 1 - \alpha_1) + \gamma)/\gamma$.

## Depends on

- [Split conformal coverage](../../../../Probability/hypothesis-testing/split-conformal-prediction/of-real-one-sub-le-measure-coe-le-split.md)

## Proof depends on

- [Split conformal coverage](../../../../Probability/hypothesis-testing/split-conformal-prediction/of-real-one-sub-le-measure-coe-le-split.md)

## Sources

- I. Gibbs and E. J. Candès, *Adaptive conformal inference under distribution shift*, Advances in Neural Information Processing Systems 34 (NeurIPS 2021), 1660–1672, Proposition 4.1. <https://proceedings.neurips.cc/paper/2021/hash/0d441de75945e5acbc865406fc9a2559-Abstract.html>
