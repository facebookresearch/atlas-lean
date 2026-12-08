# Markovian epidemic as a degree-count chain

This page concerns the degree-heterogeneous stochastic epidemic when infectious periods are exponential. It asks what process the numbers of susceptible and infective individuals of each degree follow when the initial infectives are chosen at random.

**Model (discrete heterogeneous stochastic epidemic).** A population of $N$ individuals is given. Individual $i$ has an integer *degree* $K_i \sim D$ (probabilities $d_k$), an infectious period $T_i \sim \Gamma$ with values in $[0,\infty)$, and a state $X_i(t) \in \{S, I, R\}$. Each pair $i, j$ makes contacts at the points of a Poisson process of rate $\tau K_i K_j$; a contact between a susceptible and an infective makes the susceptible infective, and an individual infected at time $t$ is removed at time $t + T_i$. All degrees, periods and contact processes are independent. Here $\tau > 0$ is the transmission parameter.

**Counts.** For each degree $k$, $S_k(t)$ and $I_k(t)$ are the numbers of individuals of degree $k$ that are susceptible, respectively infective, at time $t$. $\mathrm{Exp}(\gamma)$ is the exponential law with rate $\gamma > 0$ (mean $1/\gamma$). The $m$ initial infectives are chosen uniformly at random and all other individuals start susceptible. Every sum $\sum_l$ runs over all degrees $l$, so $\sum_l l I_l$ is the total degree of the infectives.

**Theorem.** If $\Gamma = \mathrm{Exp}(\gamma)$ and $m$ initial infectives are chosen uniformly, the counts $S_k, I_k$ of susceptibles and infectives of degree $k$ form a Markov chain with transitions $(S_k, I_k) \to (S_k - 1, I_k + 1)$ at rate $\tau k S_k \sum_l l I_l$ and $I_k \to I_k - 1$ at rate $\gamma I_k$.

## Sources

- Thomas House, "Non-Markovian stochastic epidemics in extremely heterogeneous populations", arXiv:1403.2878 (2014), Section 2.2.1 (Theorem 1). <https://doi.org/10.48550/arXiv.1403.2878>. Published version: Mathematical Modelling of Natural Phenomena 9(2) (2014), 153–160, <https://doi.org/10.1051/mmnp/20149210>; locators above refer to the arXiv version.
