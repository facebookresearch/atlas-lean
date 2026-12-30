# The Moran fixation formula solves the absorption equations exactly on isothermal graphs

Let $V$ be a set of $N\ge1$ vertices, let $W=(w_{ij})_{i,j\in V}$ be a real matrix with nonnegative entries and all row sums equal to $1$, and let $r>0$. In one step of the Moran process on $W$ from the set $S$ of mutants, a vertex $i$ is chosen with probability proportional to its fitness, $r$ for $i\in S$ and $1$ for $i\notin S$, and then a vertex $j$, which takes the type of $i$, with probability $w_{ij}$. For $0\le k\le N$ let $\rho_k$ be the [fixation probability of the Moran process](../../population-genetics/moran-model/moran-fixation.md) of size $N$ and fitness $r$ from $k$ mutants, so $\rho_k=(1-r^{-k})/(1-r^{-N})$ for $r\ne1$ and $\rho_k=k/N$ for $r=1$. The temperature of a vertex $j$ is $T_j=\sum_iw_{ij}$. The following are equivalent.

1. The function $S\mapsto\rho_{|S|}$ solves the [absorption equations](is-fixation-function.md) of $W$ with fitness $r$.
2. For every $S$ with $\emptyset\ne S\ne V$, the [weight of the edges leaving](out-weight.md) $S$ equals the [weight of the edges entering](in-weight.md) $S$.
3. All vertices have the same temperature.
4. $W$ is doubly stochastic: $T_j=1$ for every $j$.

So the first condition holds for all $r>0$ or for none. The matrix $W$ need not be irreducible here, and the absorption equations can then have further solutions.

## Depends on

- [Is Fixation Function](is-fixation-function.md)
- [Fixation probability of the Moran process](../../population-genetics/moran-model/moran-fixation.md)
- [Weight of the edges leaving a set](out-weight.md)
- [Weight of the edges entering a set](in-weight.md)

## Proof depends on

None.

## Expansion

A good expansion writes the absorption equation at $S$ as a comparison of the two edge weights, with the increments of $\rho_k$ as factors, and uses single vertices for the converse.

## Related topics

- [Isothermal theorem, "if" direction](average-fixation-eq-moran-fixation.md): the consequence of the fourth condition for one mutant at a uniformly random vertex of an irreducible $W$.
- [Universality of Moran fixation on random graphs](universality-of-moran-fixation-on-random-graphs.md): what remains when the two edge weights are only close to each other.

## Sources

- E. Lieberman, C. Hauert and M. A. Nowak, *Evolutionary dynamics on graphs*, *Nature* 433 (2005), 312–316, <https://doi.org/10.1038/nature03204>, Supplementary Notes, Definition 1, Theorem 1 and Theorem 2, for the circulation theorem and the isothermal theorem in terms of fixation probabilities (not read; unverified). The form given here, for the absorption equations and without irreducibility, and its proof are derived here.
