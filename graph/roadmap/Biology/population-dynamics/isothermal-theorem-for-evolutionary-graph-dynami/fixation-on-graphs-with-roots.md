# Fixation on graphs with roots

Let $V$ be a set of $N\ge1$ vertices, let $W=(w_{ij})_{i,j\in V}$ be a real matrix with nonnegative entries and all row sums equal to $1$, and let $r>0$. In one step of the Moran process on $W$ from the set $S$ of mutants, a vertex $i$ is chosen with probability proportional to its fitness, $r$ for $i\in S$ and $1$ for $i\notin S$, and then a vertex $j$, which takes the type of $i$, with probability $w_{ij}$. A *root* is a vertex $v$ that no other vertex can replace: $w_{iv}=0$ for all $i\ne v$.

1. If the process started from $S$ reaches $V$ with positive probability, then $S$ contains every root. In particular, if there are two or more roots, a single mutant never reaches fixation.
2. If a root $s$ is a [global source](fixation-probabilities-on-a-graph-with-a-global-source.md), then it is the only root, and the process started from $S$ reaches $V$ almost surely if $s\in S$ and $\emptyset$ almost surely if $s\notin S$. In particular a mutant at a uniformly random vertex has fixation probability $1/N$ for every $r>0$.

## Depends on

- [Fixation probabilities on a graph with a global source](fixation-probabilities-on-a-graph-with-a-global-source.md)

## Proof depends on

- [Replace](replace.md), for the mutant set after $i$ places its offspring on $j$: only the type of $j$ changes, to that of $i$.
- [Fitness](fitness.md), [Total Fitness](total-fitness.md) and [Is Fixation Function](is-fixation-function.md), for the pair-sampling law of one step, which chooses $(i,j)$ with probability $f_iw_{ij}/\sum_kf_k$.
- [Probability of an event under the uniform distribution](../../../Probability/distributions/discrete/discrete-uniform-distribution/to-measure-uniform-fintype-apply.md), for probability $1/N$ of each seed vertex.
- [Fixation probabilities on a graph with a global source](fixation-probabilities-on-a-graph-with-a-global-source.md), item 1, for absorption in $\emptyset$ or $V$ almost surely when $W$ has a global source.
- The law of total probability: an event whose conditional probability given each value of the past is $0$ has probability $0$, and the fixation probability of a uniformly random seed is the average of the conditional fixation probabilities given the seed (plain text); a countable union of events of probability zero has probability zero (plain text; Mathlib, `MeasureTheory.measure_iUnion_null`); and a walk from $s$ to $v\ne s$ enters $v$ for the first time along an edge $(i,v)$ with $i\ne v$ (plain text).

## Expansion

- Formalize the statement.

## Sources

- E. Lieberman, C. Hauert and M. A. Nowak, *Evolutionary dynamics on graphs*, *Nature* 433 (2005), 312–316, <https://doi.org/10.1038/nature03204>, p. 314 and the caption of Fig. 2, p. 313, for global sources and the fate of the graph (not read; unverified). The form given here and its proof are derived here.
