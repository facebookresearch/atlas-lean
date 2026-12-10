# Infinite diameter of a Markov decision process

Let $M$ be a Markov decision process with
a finite set of states, a finite set of actions and transition probabilities that are nonnegative
and sum to $1$ over the next state. Say that a state $s'$ is reached almost surely from a state
$s$ under a stationary deterministic policy $\pi$ if the probability $P(T > t)$ that none of the
states $s_1, \ldots, s_t$ after the first $t$ steps of $\pi$ run from $s$ is $s'$ tends to $0$ as
$t \to \infty$. Then $D(M) = \infty$ if and only if there are states $s \ne s'$ such that $s'$ is
not reached almost surely from $s$ under any stationary deterministic policy. The "if" direction
holds because a hitting time that is infinite with positive probability has infinite expectation;
the "only if" direction holds because, on a finite state space, a state that is reached almost
surely has a finite expected hitting time.

## Sources

- T. Jaksch, R. Ortner and P. Auer, *Near-optimal Regret Bounds for Reinforcement Learning*, J. Mach. Learn. Res. 11 (2010), 1563–1600, Definition 1 (the diameter) and Section 8, which notes that the diameter is infinite when some state is not reachable under any policy.
