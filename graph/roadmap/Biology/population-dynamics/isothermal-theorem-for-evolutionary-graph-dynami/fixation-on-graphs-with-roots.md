# Fixation on graphs with roots

Let $V$ be a set of $N\ge1$ vertices, let $W=(w_{ij})_{i,j\in V}$ be a real matrix with nonnegative entries and all row sums equal to $1$, and let $r>0$. In one step of the Moran process on $W$ from the set $S$ of mutants, a vertex $i$ is chosen with probability proportional to its fitness, $r$ for $i\in S$ and $1$ for $i\notin S$, and then a vertex $j$, which takes the type of $i$, with probability $w_{ij}$. A *root* is a vertex $v$ that no other vertex can replace: $w_{iv}=0$ for all $i\ne v$.

1. If the process started from $S$ reaches $V$ with positive probability, then $S$ contains every root. In particular, if there are two or more roots, a single mutant never reaches fixation.
2. If a root $s$ is a [global source](fixation-probabilities-on-a-graph-with-a-global-source.md), then it is the only root, and the process started from $S$ reaches $V$ almost surely if $s\in S$ and $\emptyset$ almost surely if $s\notin S$. In particular a mutant at a uniformly random vertex has fixation probability $1/N$ for every $r>0$.

## Depends on

- [Fixation probabilities on a graph with a global source](fixation-probabilities-on-a-graph-with-a-global-source.md)

## Proof depends on

None.

## Expansion

A good expansion proves that the type of a root never changes, and gives separate pages for the two items.

## Sources

- E. Lieberman, C. Hauert and M. A. Nowak, *Evolutionary dynamics on graphs*, *Nature* 433 (2005), 312–316, <https://doi.org/10.1038/nature03204>, p. 314 and the caption of Fig. 2, p. 313, for global sources and the fate of the graph (not read; unverified). The form given here and its proof are derived here.
