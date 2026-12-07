# Survival probability in the iterated survival game

`survivalProb a b c d a₀ n j i` is
the payoff $A(S_j; S_i)$: the probability that an individual playing $S_j$
(`switchStrategy n j`) against a partner playing $S_i$ (`switchStrategy n i`) in a game of `n`
steps is alive after the `n` steps, that is, the mass that `stateLaw` after `n` steps gives to
the states in which the individual is alive.

## Sources

- O. Salagnac and J. Wakeley, Journal of Mathematical Biology 82 (2021), Article 17, Sect. 2 (the payoff $A(S_j; S_i)$ is the probability that the individual with strategy $S_j$ is still alive after the $n$ steps of the game).
