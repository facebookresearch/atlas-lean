# Regret of Robust UCB

Let $\nu = (\nu_1, \dots, \nu_K)$ be a [stochastic $K$-armed bandit](../canonical-bandit-model/stochastic-bandit.md),
$K \ge 1$, with [finite means](../canonical-bandit-model/has-finite-means.md) $\mu_1, \dots, \mu_K$, let $\mu^*$ be its
[largest mean](../canonical-bandit-model/max-mean.md) and $\Delta_i = \mu^* - \mu_i$ the suboptimality gap of arm
$i$. Let $\varepsilon \in (0, 1]$, $c > 0$ and $v > 0$, and let $\hat\mu$ be a mean estimator that satisfies the
[robust confidence bound](robust-confidence-bound-for-a-mean-estimator.md) with parameters $(\varepsilon, c, v)$ for
every reward law $\nu_1, \dots, \nu_K$. Let $\pi$ be a policy that [follows Robust UCB](robust-ucb.md) with
parameters $\varepsilon$, $c$, $v$ and $\hat\mu$, and let $n \ge 1$. Then the
[regret](../canonical-bandit-model/regret.md) $R_n$ of $\pi$ on $\nu$ over $n$ rounds satisfies

$$
R_n \le \sum_{i : \Delta_i > 0} \Big(2c\Big(\frac{v}{\Delta_i}\Big)^{1/\varepsilon}\log n + 5\Delta_i\Big).
$$

Moreover, if $n$ is such that

$$
\log n \ge \max_{1 \le i \le K} \frac{5\Delta_i^{(1+\varepsilon)/\varepsilon}}{2cv^{1/\varepsilon}},
$$

then

$$
R_n \le n^{1/(1+\varepsilon)}\big(4Kc\log n\big)^{\varepsilon/(1+\varepsilon)}\,v^{1/(1+\varepsilon)}.
$$

Here $\log$ is the
[real logarithm](../../../../../Analysis/special-functions/elementary-transcendental-functions/real-logarithm/log.md)
and $y^{a}$, for $y \ge 0$, the
[real power](../../../../../Analysis/special-functions/elementary-transcendental-functions/real-powers/rpow.md).

## Depends on

- [The Robust UCB policy](robust-ucb.md)
- [Robust confidence bound for a mean estimator](robust-confidence-bound-for-a-mean-estimator.md)
- [Stochastic k-armed bandit](../canonical-bandit-model/stochastic-bandit.md)
- [Bandits with finite means](../canonical-bandit-model/has-finite-means.md)
- [Mean of an arm](../canonical-bandit-model/mean.md)
- [Largest mean of a bandit](../canonical-bandit-model/max-mean.md)
- [Regret of a bandit policy](../canonical-bandit-model/regret.md)
- [Real logarithm](../../../../../Analysis/special-functions/elementary-transcendental-functions/real-logarithm/log.md)
- [Real power of a real number](../../../../../Analysis/special-functions/elementary-transcendental-functions/real-powers/rpow.md)

## Proof depends on

- [The Robust UCB policy](robust-ucb.md)
- [Robust confidence bound for a mean estimator](robust-confidence-bound-for-a-mean-estimator.md)
- [Regret decomposition for stochastic bandits](../regret-decomposition-for-stochastic-bandits.md)
- [Countable subadditivity of a measure](../../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/measure-i-union-le.md)
- [Hölder's inequality, geometric-mean form](../../../../../InformationTheory/channel-coding/random-coding-bound-and-gallager-s-exponent/sum-rpow-mul-rpow-le.md)
- [Real logarithm](../../../../../Analysis/special-functions/elementary-transcendental-functions/real-logarithm/log.md)
- [Real power of a real number](../../../../../Analysis/special-functions/elementary-transcendental-functions/real-powers/rpow.md)

## Sources

- S. Bubeck, N. Cesa-Bianchi and G. Lugosi, "Bandits With Heavy Tail", IEEE Transactions on Information Theory 59(11) (2013), 7711–7717, Section I (the stochastic bandit, with reward laws $\nu_i$ of finite means $\mu_i$, and the regret $R_n$, p. 7711) and Section II, Proposition 1, inequalities (3) and (4), p. 7712. The version read is the published text. <https://doi.org/10.1109/TIT.2013.2277869>
