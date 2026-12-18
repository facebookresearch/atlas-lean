# MOSS: minimax-optimal stochastic bandits

Audibert and Bubeck's MOSS index policy achieves the minimax optimal order square root of nK regret for stochastic multi-armed bandits, removing the logarithmic factor of UCB-type policies.

**Theorem (Audibert–Bubeck, 2010).** Consider $K \ge 2$ arms with independent reward sequences, each i.i.d. with values in $[0, 1]$ and unknown means $\mu_1, \ldots, \mu_K$, and a known horizon $n \ge K$. The MOSS policy pulls each arm once and then, at each time, pulls an arm maximizing

$$
\hat\mu_{i,s} + \sqrt{\frac{\max\bigl(\ln\frac{n}{Ks}, 0\bigr)}{s}},
$$

where $s$ is the number of previous pulls of arm $i$ and $\hat\mu_{i,s}$ their empirical mean. For every such reward distribution its expected (pseudo-)regret satisfies $n\max_i\mu_i - \mathbb{E}\sum_{t=1}^n\mu_{I_t} \le 49\sqrt{nK}$. Conversely, for every policy and $n \ge K$ there is a distribution of this kind (with Bernoulli rewards) on which the expected regret is at least $\frac{1}{20}\sqrt{nK}$.

## Expansion

For the upper bound, fix an optimal arm and a threshold $\Delta_0 \approx \sqrt{K/n}$: arms with gap below $\Delta_0$ contribute at most $n\Delta_0 = O(\sqrt{nK})$. For an arm with gap $\Delta > \Delta_0$, the number of pulls beyond $s_\Delta \approx \ln(n\Delta^2/K)/\Delta^2$ is controlled by a peeling argument with a maximal inequality on the empirical means, using the positive part of the exploration bonus, which vanishes once $s > n/K$; the optimal arm's index stays above $\mu^* - \Delta/2$ except with small probability, again by a peeling argument. Summing over arms gives $O(\sqrt{nK})$ with the explicit constant $49$. The lower bound is the finite-horizon minimax construction with one arm of mean $1/2 + \epsilon$ among Bernoulli$(1/2)$ arms, as in the adversarial lower bound, which is a stochastic instance.

Key unstated prerequisites needed before this node is ready for formalization:

- Peeling arguments and Hoeffding–Azuma maximal inequalities for empirical means.
- The MOSS index with the positive-part exploration bonus.
- The finite-horizon minimax lower bound with Bernoulli arms.

## Depends on

- [Anytime regret bound for UCB1](../anytime-regret-bound-for-ucb1.md)

## Proof depends on

- [Anytime regret bound for UCB1](../anytime-regret-bound-for-ucb1.md)
- [Minimax lower bound for nonstochastic multiarmed bandits](../oblivious-adversarial-bandit-model/nonstochastic-bandit-minimax-lower-bound.md)

## Sources

- J.-Y. Audibert and S. Bubeck, "Regret bounds and minimax policies under partial monitoring", Journal of Machine Learning Research 11 (2010), 2785–2836, [jmlr.org](https://jmlr.org/papers/v11/audibert10a.html) (minimax regret bound for MOSS and the matching lower bound).
