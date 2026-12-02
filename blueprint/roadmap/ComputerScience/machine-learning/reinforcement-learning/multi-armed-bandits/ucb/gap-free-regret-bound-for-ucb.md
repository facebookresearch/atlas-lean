# Gap-free regret bound for UCB

Let $\nu = (P_1, \dots, P_k)$ be a [stochastic $k$-armed bandit](../canonical-bandit-model/stochastic-bandit.md),
$k \ge 1$, whose reward laws are $1$-subgaussian: for every arm $i$, the centred reward $x \mapsto x - \mu_i$, where
$\mu_i$ is the [mean](../canonical-bandit-model/mean.md) of arm $i$, has a
[sub-Gaussian moment-generating function](../../../../../Probability/concentration-inequalities/sub-gaussian-random-variables-and-tail-bounds/has-subgaussian-mgf.md)
with parameter $1$ under $P_i$. Let $\mu^*$ be the [largest mean](../canonical-bandit-model/max-mean.md) and
$\Delta_i = \mu^* - \mu_i$ the suboptimality gap of arm $i$. For every horizon $n \ge 1$, the
[regret](../canonical-bandit-model/regret.md) $R_n$ over $n$ rounds of the [policy UCB$(\delta)$](ucb-policy.md) with
$\delta = 1/n^2$ on $\nu$ satisfies

$$
R_n \le 8 \sqrt{n k \log n} + 3 \sum_{i=1}^k \Delta_i,
$$

where $\sqrt{\cdot}$ is the
[real square root](../../../../../Analysis/special-functions/elementary-transcendental-functions/real-square-root/sqrt.md).

## Sources

- T. Lattimore and Cs. Szepesvári, *Bandit Algorithms*, Cambridge University Press, 2020 (author copy), Theorem 7.2,
  with Section 5.3, Definition 5.2 and the remark that closes the section, after Example 5.6 (p. 79), on
  $\sigma$-subgaussian non-centred random variables and distributions, here with $\sigma = 1$,
  <https://tor-lattimore.com/downloads/book/book.pdf>.

## Depends on

- [Stochastic k-armed bandit](../canonical-bandit-model/stochastic-bandit.md)
- [Mean of an arm](../canonical-bandit-model/mean.md)
- [Sub-Gaussian moment-generating function](../../../../../Probability/concentration-inequalities/sub-gaussian-random-variables-and-tail-bounds/has-subgaussian-mgf.md)
- [Largest mean of a bandit](../canonical-bandit-model/max-mean.md)
- [Regret of a bandit policy](../canonical-bandit-model/regret.md)
- [The policy UCB(δ)](ucb-policy.md)
- [Sum over a finite set](../../../../../Algebra/big-operators/sums-and-products-over-finite-sets/sum.md)
- [Real logarithm](../../../../../Analysis/special-functions/elementary-transcendental-functions/real-logarithm/log.md)
- [Real square root](../../../../../Analysis/special-functions/elementary-transcendental-functions/real-square-root/sqrt.md)

## Proof depends on

- [Pull-count bound for UCB(δ)](pull-count-bound-for-ucb.md)
- [Regret decomposition for stochastic bandits](../regret-decomposition-for-stochastic-bandits.md)
- [Regret bound for UCB](regret-bound-for-ucb.md)
