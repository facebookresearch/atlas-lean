# Growth rate at the disease-free state

This page concerns the mean-field ODE system for a degree-heterogeneous epidemic with removal, which is the large-population limit of the degree-count Markov chain. It asks how fast small perturbations away from the state with no infection grow.

**Mean-field system.** The degree law $D$ gives probability $d_k$ to each degree $k$ in a finite degree set $\mathcal K$, and $\mathbf d = (d_k)_{k \in \mathcal K}$ is the vector of these probabilities. For every degree $l \in \mathcal K$ (so also for every degree $k$), $s_l(t)$ is the proportion of the population that is susceptible with degree $l$ at time $t$, and $\iota_l(t)$ is the proportion that is infective with degree $l$ at time $t$. With transmission rate $\beta > 0$ and removal rate $\gamma > 0$, these proportions solve

$$ \frac{ds_k}{dt} = -\beta k s_k \sum_l l\, \iota_l, \qquad \frac{d\iota_k}{dt} = \beta k s_k \sum_l l\, \iota_l - \gamma \iota_k, $$

where every sum $\sum_l$ runs over all degrees $l \in \mathcal K$. The disease-free state $(\mathbf d, \mathbf 0)$ is the state where $s_k = d_k$ and $\iota_k = 0$ for every $k$. $\mathbb E_D[K^2] = \sum_k k^2 d_k$ is the second moment of $D$. The growth rate of an unstable state is the exponential rate at which small perturbations away from it grow.

**Proposition.** The mean-field system above is a system whose disease-free state $(\mathbf d, \mathbf 0)$ is unstable with growth rate $r = \beta\, \mathbb E_D[K^2] - \gamma$ when $r > 0$.

## Sources

- Thomas House, "Non-Markovian stochastic epidemics in extremely heterogeneous populations", arXiv:1403.2878 (2014), Section 2.2.2 (Early behaviour). <https://doi.org/10.48550/arXiv.1403.2878>. Published version: Mathematical Modelling of Natural Phenomena 9(2) (2014), 153–160, <https://doi.org/10.1051/mmnp/20149210>; locators above refer to the arXiv version.
