# The diameter of a Markov decision process is at least one

Let $M$ be a Markov decision
process with a finite set of at least two states, a finite set of actions and transition
probabilities that are nonnegative and sum to $1$ over the next state. Then $1 \le D(M)$, so
$D(M) \in [1, \infty]$: every hitting time $T(s' \mid M, \pi, s)$ takes values in
$\{1, 2, \ldots\} \cup \{\infty\}$, so its expectation is at least $1$.

## Sources

- T. Jaksch, R. Ortner and P. Auer, *Near-optimal Regret Bounds for Reinforcement Learning*, J. Mach. Learn. Res. 11 (2010), 1563–1600, Definition 1, which defines the diameter; the bound follows from that definition.
