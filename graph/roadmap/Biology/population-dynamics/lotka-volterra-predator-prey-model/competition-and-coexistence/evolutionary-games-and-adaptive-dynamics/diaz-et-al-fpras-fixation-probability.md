# Diaz-Goldberg-Mertzios-Richerby-Serna-Spirakis approximation scheme for Moran fixation probabilities

On undirected graphs, the Moran process with advantageous mutants is absorbed in polynomial expected time, so its fixation probability admits a fully polynomial randomized approximation scheme.

Let $G$ be a connected undirected graph with $n$ vertices and $r > 1$ the mutant fitness (residents have fitness $1$). In the generalized Moran process a vertex is chosen to reproduce with probability proportional to fitness and its offspring replaces a uniformly random neighbour; starting from one uniformly random mutant, the process is absorbed when all vertices are mutants (fixation) or residents (extinction).

**Theorem (Díaz, Goldberg, Mertzios, Richerby, Serna and Spirakis, 2014).** The expected absorption time is bounded by a polynomial in $n$, namely

$$
\mathbb{E}[\tau] \le \frac{r}{r - 1}\,n^4,
$$

and the fixation probability is at least $1/n$; consequently there is a fully polynomial randomized approximation scheme for the fixation probability (and, for $r < 1$, for the extinction probability), obtained by simulating the process.

## Depends on

None.

## Proof depends on

- [Uniqueness of the birth-death Moran fixation probabilities on graphs](../../../../../Biology/population-dynamics/evolutionary-games-graphs-and-within-host-models/evolutionary-dynamics-on-graphs/fixation-prob-from-eq-of-harmonic.md)
- [Hoeffding's inequality for averages](../../../../../Probability/concentration-inequalities/hoeffding-s-inequality/measure-real-avg-sub-le-neg-le.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. The generalized Moran process on graphs and its absorption probabilities.
2. A potential-function argument giving polynomial bounds on the expected absorption time on undirected graphs.
3. Monte Carlo estimation with a lower bound on the fixation probability, giving the FPRAS.

## Sources

- [J. Diaz, L. A. Goldberg, G. B. Mertzios, D. Richerby, M. Serna and P. G. Spirakis, *Approximating fixation probabilities in the generalized Moran process*, Algorithmica 69 (2014), 78-91](https://doi.org/10.1007/s00453-012-9722-7)
