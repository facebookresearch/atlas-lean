# Optimal contextual bandits from offline regression oracles

Under realizability, the FALCON algorithm achieves the minimax regret of order sqrt(K T log(|F| m(T)/delta)) for contextual bandits with one offline least-squares call per epoch, and FALCON+ extends it to any offline regression oracle with an estimation-error guarantee.

**Theorem (optimal contextual bandits from offline regression oracles).** Let contexts $x_t$ and reward vectors $r_t \in [0, 1]^K$ be i.i.d., let $\mathcal{F}$ be a class of functions $\mathcal{X} \times [K] \to [0, 1]$, and assume realizability: $f^*(x, a) = \mathbb{E}[r_t(a) \mid x_t = x]$ lies in $\mathcal{F}$. Both algorithms take an epoch schedule $0 = \tau_0 < \tau_1 < \cdots$, epoch $m$ consisting of rounds $\tau_{m-1} + 1, \dots, \tau_m$, and $m(T)$ denotes the number of epochs started by round $T$. In epoch $m$ they compute a predictor $\hat f_m$ once, and in each round $t$ of the epoch play

$$
p_t(a) = \frac{1}{K + \gamma_m \bigl( \hat f_m(x_t, \hat a_t) - \hat f_m(x_t, a) \bigr)} \ (a \ne \hat a_t), \qquad p_t(\hat a_t) = 1 - \sum_{a \ne \hat a_t} p_t(a),
$$

with $\hat a_t = \operatorname*{arg\,max}_a \hat f_m(x_t, a)$. In epoch $1$ no data are available and no oracle call is made: $\hat f_1 \equiv 0$ and $\gamma_1 = 1$, so the actions of epoch $1$ are drawn uniformly from $[K]$.

1. (FALCON, finite $\mathcal{F}$.) $\hat f_m$ minimizes $\sum_{t=1}^{\tau_{m-1}} (f(x_t, a_t) - r_t(a_t))^2$ over $f \in \mathcal{F}$, using all data before epoch $m$, and $\gamma_m = c \sqrt{K \tau_{m-1} / \log(|\mathcal{F}| \log(\tau_{m-1}) m / \delta)}$ with $c = 1/30$. If $\tau_1 = 2$ and $\tau_m \le 2\tau_{m-1}$ for $m > 1$ (as for $\tau_m = 2^m$), which keeps $\log(\tau_{m-1}) > 0$ in $\gamma_m$ for every $m \ge 2$, then for every $T$, with probability at least $1 - \delta$, the regret after $T$ rounds is $O\bigl( \sqrt{K T \log(|\mathcal{F}| m(T) / \delta)} \bigr)$; with $\tau_m = 2^m$ this is $O\bigl( \sqrt{K T \log(|\mathcal{F}| \log T / \delta)} \bigr)$ with $O(\log T)$ oracle calls. Separately, for a known horizon $T$ the schedule $\tau_m = \lfloor 2 T^{1 - 2^{-m}} \rfloor$, which does not satisfy $\tau_m \le 2\tau_{m-1}$, gives regret $O\bigl( \sqrt{K T \log(|\mathcal{F}| \log T / \delta) \log\log T} \bigr)$ with $O(\log\log T)$ calls.
2. (FALCON+, general $\mathcal{F}$.) Assume an offline regression oracle such that, from $n$ i.i.d. samples $(x_i, a_i, r_i(a_i))$ with $a_i \sim p(\cdot \mid x_i)$ for a fixed action kernel $p$, it returns $\hat f$ with $\mathbb{E}_{x, a \sim p(\cdot \mid x)} (\hat f(x, a) - f^*(x, a))^2 \le \mathcal{E}_{\mathcal{F}, \delta}(n)$ with probability at least $1 - \delta$. FALCON+ feeds the oracle only the data of epoch $m - 1$, which are i.i.d. given the kernel used in that epoch, and uses $\gamma_m = c \sqrt{K / \mathcal{E}_{\mathcal{F}, \delta/(2m^2)}(\tau_{m-1} - \tau_{m-2})}$ with $c = \frac12$, where $\gamma_m = +\infty$, meaning greedy play of $\hat a_t$, if the error bound is zero. If $\tau_m \ge 2^m$ for $m \le m(T)$ and $\gamma_1 \le \cdots \le \gamma_{m(T)}$, then with probability at least $1 - \delta$ the regret after $T$ rounds is at most $\min\{T, \tau_1\}$, the regret of the first epoch, plus

$$
O\Bigl( \sqrt{K} \sum_{m=2}^{m(T)} \sqrt{\mathcal{E}_{\mathcal{F}, \delta/(2m^2)}(\tau_{m-1} - \tau_{m-2})} \, (\min\{\tau_m, T\} - \tau_{m-1}) \Bigr),
$$

with one oracle call per epoch; the last epoch is truncated at $T$, and if $m(T) = 1$ only the first-epoch term remains. Here $\mathcal{E}$ is a squared prediction error per sample, so it replaces $\log|\mathcal{F}| / n$, not $\log |\mathcal{F}|$.

## Expansion


The analysis shows that inverse-gap weighting makes the regret of every policy under the true model at most a constant times its predicted regret under $\hat f_m$ plus a term of order $K/\gamma_m$, through an implicit optimization problem; the oracle's squared-error guarantee then controls the gap between true and predicted regrets inductively over epochs. FALCON's full-history least squares needs a martingale concentration bound for finite classes, while FALCON+ uses only the previous epoch so that its oracle sees i.i.d. data, as its guarantee requires. The [fixed-kernel offline regression guarantee](fixed-kernel-offline-regression-guarantee.md) supplies the oracle assumption; pages still needed cover inverse-gap weighting and its per-round inequality, least-squares generalization for finite classes under adaptive data, the epoch schedules, and the inductive comparison of true and predicted policy regrets.

## Depends on

- [Optimal contextual bandits from online regression oracles](../squarecb-regression-oracle-reduction.md)
- [Fixed-kernel offline regression guarantee](fixed-kernel-offline-regression-guarantee.md)

## Proof depends on

- [Optimal contextual bandits from online regression oracles](../squarecb-regression-oracle-reduction.md)

## Sources

- D. Simchi-Levi and Y. Xu, *Bypassing the monster: a faster and simpler optimal algorithm for contextual bandits under realizability*, Mathematics of Operations Research 47(3), 1904-1931, 2022, Algorithms 1 and 2, Theorems 1 and 2 and Corollary 1, with numbering as in arXiv:2003.12699v5. <https://doi.org/10.1287/moor.2021.1193>
