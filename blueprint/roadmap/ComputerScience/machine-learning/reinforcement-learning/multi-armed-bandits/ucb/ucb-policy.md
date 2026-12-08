# The policy UCB(δ)

Let $k \ge 1$ and $\delta \in (0, 1]$. The *policy UCB$(\delta)$* for $k$ arms is the
[policy](../canonical-bandit-model/policy.md) $\pi = (\pi_t)_{t \ge 1}$ for which $\pi_t$ maps a history $h$ of $t - 1$
rounds to the
[probability measure](../../../../../Probability/foundations/probability-measures/is-probability-measure.md) on the arms
that puts mass $1$ on the [arm chosen by UCB$(\delta)$](ucb-arm.md) after $h$; $\pi_t$ is a probability kernel, as that
arm is a [measurable function](measurable-ucb-arm.md) of the history.

## Sources

- T. Lattimore and Cs. Szepesvári, *Bandit Algorithms*, Cambridge University Press, 2020 (author copy), Algorithm 3,
  with the policies of Section 4.6, Definition 4.7, <https://tor-lattimore.com/downloads/book/book.pdf>.

## Depends on

- [Policy for a stochastic bandit](../canonical-bandit-model/policy.md)
- [Arm chosen by UCB(δ)](ucb-arm.md)
- [The arm chosen by UCB(δ) is measurable](measurable-ucb-arm.md)
- [Probability measure](../../../../../Probability/foundations/probability-measures/is-probability-measure.md)
