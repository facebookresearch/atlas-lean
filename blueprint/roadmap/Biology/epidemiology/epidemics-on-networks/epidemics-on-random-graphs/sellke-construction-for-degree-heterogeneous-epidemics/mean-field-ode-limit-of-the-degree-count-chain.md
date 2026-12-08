# Mean-field ODE limit of the degree-count chain

This page concerns the Markov chain that counts susceptible and infective individuals of each degree in a degree-heterogeneous epidemic with exponential infectious periods. It asks what deterministic system the expected proportions of these counts follow when the population size grows large.

**Degree-count chain.** A population of $N$ individuals is given. Each individual has an integer degree drawn from a law $D$ with probabilities $d_k$ on a degree set $\mathcal K$. For each degree $k \in \mathcal K$, $S_k$ and $I_k$ are the numbers of susceptibles and infectives of degree $k$. They form a continuous-time Markov chain with transitions $(S_k, I_k) \to (S_k - 1, I_k + 1)$ at rate $\tau k S_k \sum_l l I_l$ and $I_k \to I_k - 1$ at rate $\gamma I_k$. Here $\tau > 0$ is the transmission parameter, $\gamma > 0$ is the removal rate, and every sum $\sum_l$ runs over all degrees $l \in \mathcal K$.

**Proportions.** For every degree $l \in \mathcal K$ (so also for every degree $k$), $s_l(t) = \mathbb E[S_l(t)/N]$ is the expected proportion of the population that is susceptible with degree $l$ at time $t$, and $\iota_l(t) = \mathbb E[I_l(t)/N]$ is the expected proportion of the population that is infective with degree $l$ at time $t$. The constant $\beta = \tau N$ is the scaled transmission rate.

**Theorem.** For a finite degree set and $D$ independent of $N$, with $\beta = \tau N$, the proportions $s_k = \mathbb E[S_k/N]$, $\iota_k = \mathbb E[I_k/N]$ converge as $N \to \infty$ to the solution of

$$ \frac{ds_k}{dt} = -\beta k s_k \sum_l l\, \iota_l, \qquad \frac{d\iota_k}{dt} = \beta k s_k \sum_l l\, \iota_l - \gamma \iota_k. $$

## Expansion

The ODE limit follows from Kurtz's theorem for density-dependent Markov chains after writing the rates as $N$ times functions of $S_k/N$ and $I_k/N$.

## Sources

- Thomas House, "Non-Markovian stochastic epidemics in extremely heterogeneous populations", arXiv:1403.2878 (2014), Section 2.2.1 (Theorem 2). <https://doi.org/10.48550/arXiv.1403.2878>. Published version: Mathematical Modelling of Natural Phenomena 9(2) (2014), 153–160, <https://doi.org/10.1051/mmnp/20149210>; locators above refer to the arXiv version.
