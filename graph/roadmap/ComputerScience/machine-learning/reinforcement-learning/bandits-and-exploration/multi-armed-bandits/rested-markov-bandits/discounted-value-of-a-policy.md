# Discounted value of a policy in a rested Markov bandit

Let a [rested Markov bandit](rested-markov-bandit.md) have arms $(S_i, P_i, r_i)$ for $i = 1, \dots, k$, let
$0 < \alpha < 1$ be a discount factor, fix a policy $\pi$ for the bandit and a joint state
$x \in S_1 \times \dots \times S_k$. The discounted value of $\pi$ from $x$ is

$$
V^\pi(x) = \sum_{t=0}^{\infty} \alpha^t \, \mathbb{E}^\pi_x\Bigl[r_{a_t}\bigl(x_t(a_t)\bigr)\Bigr],
$$

where, in the term of round $t$, $\mathbb{E}^\pi_x$ is the expectation under the
[law of the histories](../../../../../heuristic-search-and-planning/markov-decision-processes/history-dependent-policies/history-dependent-randomized-policies-and-trajectory-laws.md)
$(x_0, a_0, \dots, x_t, a_t, x_{t+1})$ of length $t + 1$ of $\pi$ from $x_0 = x$. The series
[converges absolutely](../../../../../heuristic-search-and-planning/markov-decision-processes/history-dependent-policies/summable-abs-discounted-reward.md).

## Depends on

- [Rested Markov bandit](rested-markov-bandit.md)
- [History-dependent randomized policies and trajectory laws](../../../../../heuristic-search-and-planning/markov-decision-processes/history-dependent-policies/history-dependent-randomized-policies-and-trajectory-laws.md)
- [Absolute summability of the discounted expected rewards](../../../../../heuristic-search-and-planning/markov-decision-processes/history-dependent-policies/summable-abs-discounted-reward.md)

## Proof depends on

None.

## Sources

- T. Lattimore and Cs. Szepesvári, *Bandit Algorithms*, Cambridge University Press, 2020 (author copy), §35.4.2,
  p. 449: the cumulative discounted reward that a policy should maximize; §35.4.1, p. 448: Assumption 35.6 and its
  remark on bounded rewards. The source writes the value as the expectation of the discounted reward series, numbers
  the rounds from $1$ and discounts round $t$ by $\alpha^{t-1}$; the page takes the series of discounted expected
  rewards, with rounds numbered from $0$ and round $t$ discounted by $\alpha^t$.
  <https://tor-lattimore.com/downloads/book/book.pdf>
