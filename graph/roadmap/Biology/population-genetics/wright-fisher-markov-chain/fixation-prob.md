# Fixation probability

For a natural number $N$, viabilities $w$ and a state
$i \in \{0, 1, \dots, 2N\}$, the absorption probability
`StochasticMatrix.absorptionProb (viabilityWF N w) i (Fin.last (2 * N))`, the limit as
$t \to \infty$ of the entry in row $i$ and column $2N$ of the $t$-th power of `viabilityWF N w`.

## Sources

- J. Felsenstein, *Theoretical Evolutionary Genetics* (version of December 2019), Section VII.8, p. 322, "Exact fixation probabilities" (the fixation probabilities $u_i$); C. M. Grinstead and J. L. Snell, *Introduction to Probability*, 2nd revised edition (1997), Section 11.2, Theorem 11.6 (the absorption probabilities $b_{ij}$).
