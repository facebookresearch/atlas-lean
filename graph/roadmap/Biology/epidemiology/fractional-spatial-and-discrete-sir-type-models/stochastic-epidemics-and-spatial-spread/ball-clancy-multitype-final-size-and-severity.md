# Ball–Clancy final size and severity of a multitype stochastic epidemic

For a multitype general stochastic epidemic with type-dependent infectivity, susceptibility and arbitrary infectious periods, a multitype Wald identity determines the exact joint law of the final sizes by type, and as populations grow the final size vector satisfies a law of large numbers and a central limit theorem.

Let types $i=1,\dots,r$ have $n_i$ initial susceptibles and $m_i$ initial infectives, let a type-$j$ infective make infectious contacts with each type-$i$ susceptible at rate $\beta_{ij}/N$, and let type-$j$ infectious periods be i.i.d. with Laplace transform $\phi_j$. Let $Z_i$ be the number of type-$i$ susceptibles ultimately infected, and for $k=(k_1,\dots,k_r)$ with $0\le k_i\le n_i$ set $\theta_j(k)=\sum_i\beta_{ij}k_i/N$.

**Theorem (Ball and Clancy, 1993).** Under the hypotheses above, for every such $k$,

$$
\mathbb{E}\left[\prod_{i=1}^{r}\binom{n_i-Z_i}{k_i}\Big/\prod_{j=1}^{r}\phi_j\bigl(\theta_j(k)\bigr)^{Z_j+m_j}\right]=\prod_{i=1}^{r}\binom{n_i}{k_i},
$$

which determines the joint law of $(Z_1,\dots,Z_r)$, and extending with the severities gives their joint law. For the limit theorems assume moreover that $\beta_{ij}>0$ and $\mathbb{E}T_j>0$ for all $i,j$, where $T_j$ is the type-$j$ infectious period, so that every type can infect every type; that the infectious periods have finite variances; that $n_i/N=\pi_i+o(N^{-1/2})$ with $\pi_i>0$; that the numbers of initial infectives are fixed with at least one; and that $\rho(M)>1$ for the positive matrix $M_{ij}=\pi_i\beta_{ij}\mathbb{E}T_j$. Then, conditionally on total size at least $\log N$ (an event whose probability tends to the survival probability of the approximating multitype branching process started from the initial infectives, which is positive), $Z_i/n_i$ converges in probability to $\tau_i$, the maximal solution in $[0,1]^r$ of $1-\tau_i=\exp\bigl(-\sum_j\beta_{ij}\pi_j\mathbb{E}T_j\,\tau_j\bigr)$, and $\sqrt N(Z_i/n_i-\tau_i)_i$ is asymptotically Gaussian.

## Depends on

None.

## Proof depends on

- [Optional stopping for submartingales at a bounded stopping time](../../../../Probability/martingales/optional-stopping-theorem/bounded-optional-stopping.md)
- [Multitype final-size equation and convergence of its fixed-point iteration](../../sir-seir-and-sis-models/kermack-mckendrick-sir-model/final-symptomatic-size-of-epidemics/multitype-final-size-fixed-point-iteration.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Multitype epidemic with general infectious periods and its multitype Wald identity.
2. Triangular system for the joint final-size law and extension to severities.
3. Law of large numbers via the multitype final-size equation and the central limit theorem.

## Sources

- [F. Ball and D. Clancy, *The final size and severity of a generalised stochastic multitype epidemic model*, Advances in Applied Probability 25 (1993), 721-736](https://doi.org/10.2307/1427788)
