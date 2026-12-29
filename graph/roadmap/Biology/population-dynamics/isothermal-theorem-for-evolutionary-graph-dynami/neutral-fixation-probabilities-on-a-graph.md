# Neutral fixation probabilities on a graph add up to one

Let $V$ be a set of $N\ge1$ vertices, let $W=(w_{ij})_{i,j\in V}$ be a real matrix with nonnegative entries and all row sums equal to $1$, and let $r>0$. In one step of the Moran process on $W$ from the set $S$ of mutants, a vertex $i$ is chosen with probability proportional to its fitness, $r$ for $i\in S$ and $1$ for $i\notin S$, and then a vertex $j$, which takes the type of $i$, with probability $w_{ij}$. Let $r=1$, and let $\varphi(S)$ be the probability that the process started from $S$ reaches $V$.

1. Suppose that for every vertex $v$ the process started from $\{v\}$ reaches $\emptyset$ or $V$ almost surely. Then

    $$
    \varphi(S)=\sum_{v\in S}\varphi(\{v\})\quad(S\subseteq V),\qquad \sum_{v\in V}\varphi(\{v\})=1 .
    $$

    In particular a neutral mutant at a uniformly random vertex has fixation probability $1/N$.
2. Suppose that $W$ has a [global source](fixation-probabilities-on-a-graph-with-a-global-source.md). Then the assumption of the first item holds, and $\pi_v=\varphi(\{v\})$ is the only probability vector on $V$ with

    $$
    \pi_i\sum_{j\in V}w_{ji}=\sum_{j\in V}w_{ij}\,\pi_j\qquad(i\in V).
    $$

## Depends on

- [Fixation probabilities on a graph with a global source](fixation-probabilities-on-a-graph-with-a-global-source.md)

## Proof depends on

- [Is Fixation Function](is-fixation-function.md)

## Expansion

A good expansion gives every vertex a type of its own and follows all types in one process, whose steps do not depend on the types when $r=1$.

## Related topics

- [Reproductive values and neutral fixation probability](../../population-genetics/moran-model/weak-selection-fixation-probabilities/reproductive-value-and-neutral-fixation.md): the additivity and the linear system for general replacement rules. If the column sum $\sum_iw_{is}$ of some global source $s$ is positive, the second item is its case for the Moran process on a graph, where $i$ replaces $j$ with probability $w_{ij}/N$ in a neutral step.

## Sources

- B. Allen and A. McAvoy, *A mathematical formalism for natural selection with arbitrary spatial and genetic structure*, *Journal of Mathematical Biology* 78 (2019), 1147–1210, <https://doi.org/10.1007/s00285-018-1305-z>, Theorem 7, for the linear system and the additivity under general replacement rules (not read; unverified).
- A. McAvoy and B. Allen, *Fixation probabilities in evolutionary dynamics under weak selection*, *Journal of Mathematical Biology* 82 (2021), 14, <https://doi.org/10.1007/s00285-021-01568-4>, Eqs. 12a–12b, for the same result (not read; unverified).
- The first item, under the assumption of absorption alone, and the proofs of both items are derived here.
