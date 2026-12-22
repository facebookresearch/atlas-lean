# Arm chosen by UCB(δ)

Let $k \ge 1$ and let $\delta$ be a real number. Consider a [history](../canonical-bandit-model/history.md)
$(a_1, x_1, \dots, a_{t-1}, x_{t-1})$ of $t - 1$ rounds of a $k$-armed bandit, $t \ge 1$, let $T_i(t - 1)$ be the
[pull count](../canonical-bandit-model/pull-count.md) of arm $i$ in it and, when $T_i(t - 1) \ge 1$, let

$$
\hat\mu_i(t - 1) = \frac{1}{T_i(t - 1)} \sum_{s \le t - 1, \ a_s = i} x_s
$$

be the empirical mean of the rewards of arm $i$. The *UCB index* of arm $i$ is the element of
$\mathbb R \cup \{+\infty\}$

$$
\mathrm{UCB}_i(t - 1, \delta) = +\infty \quad \text{if } T_i(t - 1) = 0, \qquad
\mathrm{UCB}_i(t - 1, \delta) = \hat\mu_i(t - 1) + \sqrt{\frac{2 \log(1/\delta)}{T_i(t - 1)}}
  \quad \text{otherwise},
$$

where $1/\delta = 0$ for $\delta = 0$, $\log$ is the
[real logarithm](../../../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-logarithm/log.md)
and $\sqrt{\cdot}$ the
[real square root](../../../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-square-root/sqrt.md).
The *arm chosen by UCB$(\delta)$* after this history is the least arm $i \in \{1, \dots, k\}$ at which
$\mathrm{UCB}_i(t - 1, \delta)$ is largest.

## Remarks

The source takes $\delta \in (0, 1]$, a special case, for which $\log(1/\delta) \ge 0$. It chooses an arm that
maximizes the index and does not say how ties are broken; the least such arm is taken here, as for
[UCB1 with least-index tie-breaking](../ucb1/ucb1-arm.md).

In the formal statement, applied to a history of the first $t$ rounds, the definition chooses the arm of round
$t + 1$, maximizing $\mathrm{UCB}_i(t, \delta)$: the source's round $t$ is the formal round $t + 1$. Arms are counted
from $0$, the arm $i$ being stored as $i - 1$, so that the least arm is the first maximizer in the list
$0, 1, \dots, k - 1$. The index lies in the extended real line $[-\infty, +\infty]$, whose top element is $+\infty$;
it is never $-\infty$.

## Sources

- T. Lattimore and Cs. Szepesvári, *Bandit Algorithms*, Cambridge University Press, 2020 (author copy), Section 7.1,
  equation (7.2) and Algorithm 3, <https://tor-lattimore.com/downloads/book/book.pdf>.
