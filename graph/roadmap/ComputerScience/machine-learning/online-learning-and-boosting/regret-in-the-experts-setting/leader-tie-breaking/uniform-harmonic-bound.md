# Loss of uniform random tie-breaking among current leaders

For $n>0$ experts with binary losses, predict each round by sampling uniformly from those at
the least cumulative loss. The expected total loss over any fixed finite sequence is at most
$H_n L_* + H_n-1$, where $H_n$ is the $n$th harmonic number and $L_*$ is the best expert's
total loss on the whole sequence.
The leaders are recomputed after every round, including rounds on which they all lose.

## Remarks

The weaker logarithmic form is [Randomized greedy loss bound $\ln N + (1 + \ln N) L_{\min}$](../randomized-greedy-logarithmic-loss-bound.md).

## Sources

- Blum and Mansour, [*Learning, Regret Minimization, and Equilibria*](http://www.cs.cmu.edu/~avrim/ML10/regret-chapter.pdf), *Algorithmic Game Theory* (2007), Chapter 4, Theorem 4.4, pp. 10–11 of the author-hosted chapter, states the natural-logarithm inequality for binary losses. The bound with the explicit $H_n$ coefficient, including the zero-horizon case, is proved here.
