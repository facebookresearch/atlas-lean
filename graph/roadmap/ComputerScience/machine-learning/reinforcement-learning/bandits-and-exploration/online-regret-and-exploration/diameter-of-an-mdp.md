# Diameter of a Markov decision process

Let $M$ be a Markov decision process with a finite
set of states $S$, a finite set of actions $A$ and transition probabilities $p(s' \mid s, a)$ that
are nonnegative and sum to $1$ over $s'$. For a stationary deterministic policy $\pi : S \to A$
and states $s, s'$, let $T(s' \mid M, \pi, s)$ be the first time step $t \ge 1$ at which the state
is $s'$ when $\pi$ is run on $M$ from $s$, or $\infty$ if there is none, with expectation
$\mathbb{E}[T(s' \mid M, \pi, s)] = \sum_{t \ge 0} P(T > t) \in [0, \infty]$. The diameter of $M$
is

$$D(M) = \sup_{s \ne s'} \inf_{\pi : S \to A} \mathbb{E}\big[T(s' \mid M, \pi, s)\big],$$

the supremum over the ordered pairs of distinct states and the infimum over the stationary
deterministic policies, both over finite sets and taken in $[0, \infty]$, with the conventions that
a supremum over no pairs is $0$ and an infimum over no policies is $\infty$.

## Sources

- [T. Jaksch, R. Ortner and P. Auer, *Near-optimal Regret Bounds for Reinforcement Learning* (Definition 1)](<https://www.jmlr.org/papers/volume11/jaksch10a/jaksch10a.pdf>) (not read; unverified), which writes the supremum and the infimum as a maximum and a minimum, for a Markov decision process with at least two states (not read; unverified). The conventions for fewer than two states and for no actions are added here.
