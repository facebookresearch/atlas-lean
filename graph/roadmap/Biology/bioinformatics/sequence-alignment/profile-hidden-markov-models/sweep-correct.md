# Sweep correct

For any real-weighted HMM with finite states and decidable state and symbol equality, any
observation stream, any labeling of columns by transitions or emissions, and predecessor sets
containing every edge of nonzero weight, the sweep at each $t$ returns the forward vector and, at
every final state $m$, the sum over paths of $t + 1$ states ending in $m$ of their joint weight
times the indicated path count. No positivity, terminal transition or nonzero likelihood is assumed.

## Sources

- generalising Churbanov and Winters-Hilt (2008), Methods, Eqs. (3)–(6) and Theorem 1, which state these path sums for hidden Markov models with probability parameters (Theorem 1 for the emission counts).
