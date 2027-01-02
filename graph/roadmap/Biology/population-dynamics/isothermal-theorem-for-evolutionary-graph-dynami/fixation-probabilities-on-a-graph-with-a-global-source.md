# Fixation probabilities on a graph with a global source

Let $V$ be a set of $N\ge1$ vertices, let $W=(w_{ij})_{i,j\in V}$ be a real matrix with nonnegative entries and all row sums equal to $1$, and let $r>0$. In one step of the Moran process on $W$ from the set $S$ of mutants, a vertex $i$ is chosen with probability proportional to its fitness, $r$ for $i\in S$ and $1$ for $i\notin S$, and then a vertex $j$, which takes the type of $i$, with probability $w_{ij}$. A vertex $s$ is a *global source* if every other vertex can be reached from $s$ along edges $(i,j)$ with $w_{ij}>0$. If $W$ is irreducible, every vertex is a global source.

1. If $W$ has a global source, then from every set $S$ of mutants the process reaches $\emptyset$ or $V$ almost surely. The [absorption equations](is-fixation-function.md) of $W$ with fitness $r$ have exactly one solution $\varphi$, and $\varphi(S)$ is the probability that the process started from $S$ reaches $V$.
2. If $W$ is irreducible, then $0<\varphi(S)<1$ for every $S$ with $\emptyset\ne S\ne V$.

## Depends on

- [Is Fixation Function](is-fixation-function.md)
- [Replace](replace.md)

## Proof depends on

- [Absorption is certain when every state reaches the absorbing set](../../../Probability/markov-chains/stationary-laws-reversibility-and-absorption-in-finite-chains/absorption-probabilities-of-finite-markov-chains/sum-lim-under-pow-apply-eq-one.md)

## Expansion

A good expansion lets the type of a global source spread along a tree of edges, and reads the absorption equations as the equations of a finite absorbing chain on the sets of vertices.

## Sources

- E. Lieberman, C. Hauert and M. A. Nowak, *Evolutionary dynamics on graphs*, *Nature* 433 (2005), 312–316, <https://doi.org/10.1038/nature03204>, p. 314, for the notion of a global source (not read; unverified). The statement is derived here.
