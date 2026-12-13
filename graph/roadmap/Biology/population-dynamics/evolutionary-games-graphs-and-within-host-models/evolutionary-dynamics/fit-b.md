# Fitness of a `B` individual in the two-strategy Moran game

In a population of `N`
individuals with pay-off matrix `!![a, b; c, d]`, intensity of selection `w` and `i` individuals
of type `A`, a `B` individual meets the `N - 1` others, so it scores
`c i / (N-1) + d (N-i-1) / (N-1)`, and its fitness is
`g i = 1 - w + w (c i / (N-1) + d (N-i-1) / (N-1))`. The definition accepts any real parameters,
with `x / 0` read as `0` at `N = 1`.

## Sources

- E. P. Souza, E. M. Ferreira and A. G. M. Neves, "Fixation probabilities for the Moran process in evolutionary games with two strategies: graph shapes and large population asymptotics", arXiv:1805.00117 (2018), Section 2, Eq. (3).
