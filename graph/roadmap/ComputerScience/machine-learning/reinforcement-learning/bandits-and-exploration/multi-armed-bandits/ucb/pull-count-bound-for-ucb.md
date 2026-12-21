# Pull-count bound for UCB(δ)

Let $\nu = (P_1, \dots, P_k)$ be a [stochastic $k$-armed bandit](../canonical-bandit-model/stochastic-bandit.md),
$k \ge 1$, whose reward laws are $1$-subgaussian: for every arm $i$, the centred reward $x \mapsto x - \mu_i$, where
$\mu_i$ is the [mean](../canonical-bandit-model/mean.md) of arm $i$, has a
[sub-Gaussian moment-generating function](../../../../../../Probability/concentration-inequalities/sub-gaussian-random-variables-and-tail-bounds/has-subgaussian-mgf.md)
with parameter $1$ under $P_i$. Let $\mu^*$ be the [largest mean](../canonical-bandit-model/max-mean.md) and
$\Delta_i = \mu^* - \mu_i$ the suboptimality gap of arm $i$. For every horizon $n \ge 0$ and every arm $i$ with
$\Delta_i > 0$, the [pull count](../canonical-bandit-model/pull-count.md) $T_i(n)$ of arm $i$ over the first $n$ rounds
of the [policy UCB$(\delta)$](ucb-policy.md) with $\delta = 1/n^2$, where $1/0 = 0$, satisfies

$$
\mathbb E_{\nu,\pi}[T_i(n)] \le 3 + \frac{16 \log n}{\Delta_i^2},
$$

where $\log$ is the
[real logarithm](../../../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-logarithm/log.md)
and the expectation is taken under the
[canonical bandit model](../stochastic-k-armed-bandits-canonical-history-law-and-regret.md) $\mathbb P_{\nu,\pi}$ of
$\nu$ and this policy $\pi$.

## Remarks

For $n = 0$, $\delta = 0$, the pull count over no round is $0$ and $\log 0 = 0$. The source takes $n \ge 1$, a special
case. In the formal statement, the bound is written $16 \log n / \Delta_i^2 + 3$, and arms are counted from $0$, the
arm $i$ being stored as $i - 1$.

## Sources

- T. Lattimore and Cs. Szepesvári, *Bandit Algorithms*, Cambridge University Press, 2020 (author copy), proof of Theorem
  7.1, its last display, which bounds $\mathbb E[T_i(n)]$ for each suboptimal arm $i$ in the reward-stack model, with
  Section 4.6, p. 65 (the models give the same law of the history), Corollary 5.5 for the concentration of the empirical
  means, and Section 5.3, Definition 5.2 and the remark that closes the section, after Example 5.6 (p. 79), on
  $\sigma$-subgaussian non-centred random variables and distributions, here with $\sigma = 1$,
  <https://tor-lattimore.com/downloads/book/book.pdf>.
