# The policy UCB(δ)

Let $k \ge 1$ and let $\delta$ be a real number. The *policy UCB$(\delta)$* for $k$ arms is the
[policy](../canonical-bandit-model/policy.md) $\pi = (\pi_t)_{t \ge 1}$ for which $\pi_t$ maps a history $h$ of $t - 1$
rounds to the
[probability measure](../../../../../../Probability/foundations/probability-measures/is-probability-measure.md) on the arms
that puts mass $1$ on the [arm chosen by UCB$(\delta)$](ucb-arm.md) after $h$.

## Remarks

Each $\pi_t$ is a probability kernel, as the arm chosen is a [measurable function](measurable-ucb-arm.md) of the
history. The source takes $\delta \in (0, 1]$, a special case. In the formal statement, rounds are counted from $0$:
the kernel indexed by $t$ maps a history of $t$ rounds to the point mass at the arm chosen after it, and it is
$\pi_{t+1}$.

## Sources

- T. Lattimore and Cs. Szepesvári, *Bandit Algorithms*, Cambridge University Press, 2020 (author copy), Algorithm 3,
  with the policies of Section 4.6, Definition 4.7, <https://tor-lattimore.com/downloads/book/book.pdf>.
