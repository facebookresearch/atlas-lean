# Embeddable Markov matrix

A real $d \times d$ matrix $M$ is *embeddable* if $M = e^Q$ for
a Markov generator $Q$: a real $d \times d$ matrix whose off-diagonal entries are nonnegative and
whose rows sum to $0$. Then $M$ is the transition matrix at time $1$ of the time-homogeneous
continuous-time Markov chain with generator $Q$, whose transition matrix at time $t \ge 0$ is
$e^{tQ}$.

## Sources

- M. Baake and J. Sumner, *Notes on Markov embedding*, Linear Algebra Appl. 594 (2020), 262–299 (not read); numbering of arXiv:1903.08736v2 (the version read), Section 2, p. 2.
