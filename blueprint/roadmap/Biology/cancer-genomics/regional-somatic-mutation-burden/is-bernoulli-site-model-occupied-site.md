# Base occupancy of a Poisson process is a Bernoulli model

If the mutations are the points
of a Poisson process `N` of rate `r` per base, the bases `s = 0, 1, 2, …` are occupied
independently, each with probability `1 - e^{-r}`: recording at each base whether it carries at
least one mutation gives the discrete model with `q = 1 - e^{-r}` (`occupancyProb r`), not
`q = r`.

## Sources

- S. Karlin, H. M. Taylor, *A First Course in Stochastic Processes*, 2nd ed., Academic Press (1975), ch. 4.
