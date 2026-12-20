# Oracle-efficient optimal contextual bandits

The ILOVETOCONBANDITS algorithm attains the optimal regret of order sqrt(K T ln(T|Pi|/delta)) for stochastic contextual bandits, and with a doubling or warm-started quadratic epoch schedule it calls a cost-sensitive classification oracle only about sqrt(K T / ln(|Pi|/delta)) times.

**Theorem (oracle-efficient optimal contextual bandits).** Let contexts and reward vectors be i.i.d. with rewards in $[0, 1]^K$, let $\Pi$ be a finite policy class, and let the oracle return $\operatorname*{arg\,max}_{\pi \in \Pi} \sum_s c_s(\pi(x_s))$ for any dataset of contexts and cost vectors. Fix $\delta \in (0, 1)$ and an epoch schedule $0 = \tau_0 < \tau_1 < \cdots$ with $\tau_{m+1} - \tau_m = O(\tau_m)$, and set

$$
\mu_m = \min\Bigl\{ \frac{1}{2K}, \ \sqrt{\frac{\ln(16 \tau_m^2 |\Pi| / \delta)}{K \tau_m}} \Bigr\} .
$$

At the end of epoch $m$ (round $t = \tau_m$) the algorithm computes a subdistribution $Q_m$ on $\Pi$, that is, nonnegative weights with $\sum_\pi Q_m(\pi) \le 1$, solving the problem (OP): with $\widehat{\operatorname{Reg}}_t(\pi)$ the importance-weighted empirical regret of $\pi$ on the history $H_t$, $b_\pi = \widehat{\operatorname{Reg}}_t(\pi) / (100 \mu_m)$ and $Q^{\mu}(a \mid x) = (1 - K\mu) \sum_{\pi : \pi(x) = a} Q(\pi) + \mu$, find nonnegative $Q$ with $\sum_\pi Q(\pi) \le 1$ and

$$
\sum_{\pi \in \Pi} Q(\pi) \, b_\pi \le 2K, \qquad \widehat{\mathbb{E}}_{x \sim H_t}\Bigl[ \frac{1}{Q^{\mu_m}(\pi(x) \mid x)} \Bigr] \le 2K + b_\pi \quad \text{for all } \pi \in \Pi ,
$$

During epoch $m + 1$ it completes $Q_m$ to a distribution $\tilde Q_m$ by putting the leftover mass $1 - \sum_\pi Q_m(\pi)$ on the empirically best policy, and samples the action at context $x$ from the kernel $\tilde Q_m^{\mu_m}(\cdot \mid x)$.

1. If (OP) is solved whenever required, then with probability at least $1 - \delta$ the regret after $T$ rounds is $O\bigl( \sqrt{K T \ln(T |\Pi| / \delta)} + K \ln(T |\Pi| / \delta) \bigr)$.
2. The source's coordinate-descent procedure, started from $Q = 0$, solves (OP) within $4 \ln(1/(K\mu_m)) / \mu_m$ iterations, each making one oracle call. With the doubling schedule $\tau_m = 2^{m-1}$ the total number of oracle calls over $T$ rounds is $\widetilde O\bigl( \sqrt{K T / \ln(|\Pi|/\delta)} \bigr)$.
3. With the warm start $Q_{\mathrm{init}} = Q_{m-1}$ and the schedule $(\tau_1, \tau_2) = (3, 5)$, $\tau_m = m^2$ for $m \ge 3$, with high probability the total number of oracle calls is again $\widetilde O\bigl( \sqrt{K T / \ln(|\Pi|/\delta)} \bigr)$, spread over $O(\sqrt T)$ calls to the coordinate-descent procedure.

The call counts depend on the schedule: solving (OP) from scratch at every round ($\tau_m = m$) would cost $\widetilde O\bigl( \sqrt{K T^3 / \ln(|\Pi|/\delta)} \bigr)$ calls.

## Expansion

The two constraints of (OP) say that $Q$ has small empirical regret and that every policy's reward estimate under the smoothed $Q$ has variance controlled by its own empirical regret; a Freedman-inequality argument shows they make empirical and true regrets uniformly close, giving the regret bound. A potential-function argument bounds the number of coordinate-descent steps, each of which calls the oracle once on importance-weighted costs. Pages needed: the inverse-propensity estimator and its variance, the problem (OP), the uniform concentration via Freedman's inequality, the regret decomposition over epochs, and the coordinate-descent iteration bound.

## Depends on

- [Contextual bandits with online regression oracles](../contextual-bandit-regression-oracle.md)

## Proof depends on

- [Contextual bandits with online regression oracles](../contextual-bandit-regression-oracle.md)

## Sources

- A. Agarwal, D. Hsu, S. Kale, J. Langford, L. Li and R. E. Schapire, *Taming the monster: a fast and simple algorithm for contextual bandits*, Proceedings of the 31st International Conference on Machine Learning (ICML 2014), PMLR 32(2), 1638-1646, 2014; numbering of arXiv:1402.0555v2, Algorithm 1, problem (OP), Theorems 2 and 3 and Lemmas 2 and 3. <https://arxiv.org/abs/1402.0555v2>
