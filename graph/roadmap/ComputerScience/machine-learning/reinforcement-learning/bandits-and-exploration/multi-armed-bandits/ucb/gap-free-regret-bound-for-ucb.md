# Gap-free regret bound for UCB

Let $\nu = (P_1, \dots, P_k)$ be a [stochastic $k$-armed bandit](../canonical-bandit-model/stochastic-bandit.md),
$k \ge 1$, whose reward laws are $1$-subgaussian: for every arm $i$, the centred reward $x \mapsto x - \mu_i$, where
$\mu_i$ is the [mean](../canonical-bandit-model/mean.md) of arm $i$, has a
[sub-Gaussian moment-generating function](../../../../../../Probability/concentration-inequalities/sub-gaussian-random-variables-and-tail-bounds/has-subgaussian-mgf.md)
with parameter $1$ under $P_i$. Let $\mu^*$ be the [largest mean](../canonical-bandit-model/max-mean.md) and
$\Delta_i = \mu^* - \mu_i$ the suboptimality gap of arm $i$. For every horizon $n \ge 0$, the
[regret](../canonical-bandit-model/regret.md) $R_n$ over $n$ rounds of the [policy UCB$(\delta)$](ucb-policy.md) with
$\delta = 1/n^2$, where $1/0 = 0$, on $\nu$ satisfies

$$
R_n \le 8 \sqrt{n k \log n} + 3 \sum_{i=1}^k \Delta_i,
$$

where $\log$ is the
[real logarithm](../../../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-logarithm/log.md)
and $\sqrt{\cdot}$ the
[real square root](../../../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-square-root/sqrt.md).

## Remarks

For $n = 0$, $\delta = 0$, the regret over no round is $0$ and $\log 0 = 0$. The source takes $n \ge 1$, a special
case. In the formal statement, arms are counted from $0$, the arm $i$ being stored as $i - 1$.

## Sources

- T. Lattimore and Cs. Szepesvári, *Bandit Algorithms*, Cambridge University Press, 2020 (author copy), Theorem 7.2,
  with Section 5.3, Definition 5.2 and the remark that closes the section, after Example 5.6 (p. 79), on
  $\sigma$-subgaussian non-centred random variables and distributions, here with $\sigma = 1$,
  <https://tor-lattimore.com/downloads/book/book.pdf>.
