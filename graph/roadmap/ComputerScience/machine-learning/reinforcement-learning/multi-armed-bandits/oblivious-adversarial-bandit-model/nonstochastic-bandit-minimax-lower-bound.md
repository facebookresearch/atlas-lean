# Minimax lower bound for nonstochastic multiarmed bandits

Auer, Cesa-Bianchi, Freund and Schapire proved that every algorithm for the adversarial multi-armed bandit problem has expected regret at least a constant times the square root of K T against some oblivious reward sequence.

**Theorem (Auer–Cesa-Bianchi–Freund–Schapire, 2002).** Consider the $K$-armed bandit problem, $K \ge 2$, over $T \ge 1$ rounds, with rewards $x_t(i) \in [0, 1]$ and bandit feedback. Let $\epsilon = \min\{1/4, \frac14\sqrt{K/T}\}$ and draw a good arm $J$ uniformly from $[K]$; conditionally on $J = j$, let all rewards $x_t(i)$ be independent Bernoulli variables, with mean $1/2 + \epsilon$ if $i = j$ and mean $1/2$ otherwise. Then for every (possibly randomized) algorithm,

$$
\mathbb{E}_J\,\mathbb{E}\Bigl[\sum_{t=1}^T x_t(J) - \sum_{t=1}^T x_t(I_t)\ \Bigm|\ J\Bigr] \ge \frac{1}{20}\min\{\sqrt{KT},\ T\},
$$

the inner expectation taken over the rewards and the algorithm's randomness given the good arm. (Comparing with $\max_i\mathbb{E}[\sum_tx_t(i)]$ after averaging over $J$ would be wrong: unconditionally all arms have the same mean.) Since $\max_i\sum_tx_t(i) \ge \sum_tx_t(J)$ pointwise, some fixed (oblivious) reward sequence in the support forces expected regret $\mathbb{E}[\max_i\sum_tx_t(i) - \sum_tx_t(I_t)]$ at least $\frac{1}{20}\min\{\sqrt{KT}, T\}$, so the regret bounds of Exp3-type algorithms are optimal up to logarithmic factors.

## Expansion

Compare each instance in which arm $i$ is good with the reference instance in which all arms have mean $1/2$. Under the reference instance, the expected number of pulls $\mathbb{E}_0[N_i]$ sums to $T$, so a typical arm is pulled at most $T/K$ times. The relative entropy between the observation distributions under the reference and the $i$-th instance is $\mathbb{E}_0[N_i]\,\mathrm{KL}(\tfrac12 \,\|\, \tfrac12 + \epsilon) \le 4\epsilon^2\mathbb{E}_0[N_i]$ (valid since $\epsilon \le 1/4$), and Pinsker's inequality bounds $\mathbb{E}_i[N_i] - \mathbb{E}_0[N_i]$ by $T\sqrt{2\epsilon^2\mathbb{E}_0[N_i]}$. Averaging over $i$ gives $\mathbb{E}[N_{\mathrm{good}}] \le T/K + T\epsilon\sqrt{2T/K}$, and the regret is $\epsilon(T - \mathbb{E}[N_{\mathrm{good}}])$; the choice of $\epsilon$ yields the bound, with the cap $\epsilon \le 1/4$ producing the $\min\{\cdot, T\}$.

Key unstated prerequisites needed before this node is ready for formalization:

- Change-of-measure arguments for bandit observation sequences with Bernoulli rewards.
- Pinsker's inequality and Bernoulli relative entropy estimates for $\epsilon \le 1/4$.

## Depends on

- [Exp3 with uniform mixing: weak regret $(e-1)\gamma G_{\max} + K \ln K/\gamma$](../../../online-learning-and-boosting/regret-in-the-experts-setting/exp3-gamma-weak-regret.md)

## Proof depends on

- [Exp3 with uniform mixing: weak regret $(e-1)\gamma G_{\max} + K \ln K/\gamma$](../../../online-learning-and-boosting/regret-in-the-experts-setting/exp3-gamma-weak-regret.md)
- [General $\Omega(\sqrt{T \ln N})$ lower bound on expected external regret](../../../online-learning-and-boosting/regret-in-the-experts-setting/sqrt-t-log-n-experts-lower-bound.md)

## Sources

- P. Auer, N. Cesa-Bianchi, Y. Freund and R. E. Schapire, "The nonstochastic multiarmed bandit problem", SIAM Journal on Computing 32(1) (2002), 48–77, [doi:10.1137/S0097539701398375](https://doi.org/10.1137/S0097539701398375) (lower bound theorem for the adversarial bandit problem).
