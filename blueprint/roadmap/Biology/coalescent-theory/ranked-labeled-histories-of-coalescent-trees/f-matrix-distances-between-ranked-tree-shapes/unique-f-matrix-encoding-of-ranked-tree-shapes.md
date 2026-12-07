# Unique F-matrix encoding of ranked tree shapes

This page is about the F matrix. The F matrix is a lower-triangular integer matrix that records how the lineages of a ranked tree shape branch over its ordered time intervals, under isochronous or heterochronous sampling. The page asks whether two different ranked tree shapes can have the same F matrix.

**Ranked tree shapes.** A ranked tree shape $T^R$ with $n$ leaves is a rooted binary unlabeled tree together with a total order of its $n-1$ internal (coalescence) nodes in time. For isochronous sampling at time $u_n = 0$, let $u_{n-1} < \dots < u_1$ be the coalescence times, with time increasing towards the root.

**F matrix.** The F matrix of $T^R$ is the $(n-1)\times(n-1)$ lower-triangular integer matrix with $F_{i,j} = 0$ for $i < j$ and, for $1 \le j \le i$,

$$F_{i,j} = \#\{\text{lineages extant in } (u_{j+1}, u_j) \text{ that do not bifurcate anywhere in } (u_{i+1}, u_j)\}.$$

In particular $F_{i,i} = i+1$, the number of lineages in the $i$-th interval.

**Heterochronous sampling.** If the $n$ leaves are sampled at $m$ distinct sampling events, let $0 = u_{n+m-1} < u_{n+m-2} < \dots < u_1$ be the $n+m-1$ ordered change points of $T^R$. These are the $n-1$ coalescence times and the $m$ sampling times, and at each of them the number of branches changes by a coalescence or by a sampling event. The F matrix is then the $(n+m-2)\times(n+m-2)$ lower-triangular integer matrix with $F_{i,j} = 0$ for $i < j$ and, for $1 \le j \le i$,

$$F_{i,j} = \#\{\text{lineages extant in } (u_{j+1}, u_j) \text{ that neither bifurcate nor become extinct anywhere in } (u_{i+1}, u_j)\},$$

where, traversing forward in time (tipward), a lineage becomes extinct when it ends in a sample at a sampling event. Branch lengths and the values of the change points do not enter the ranked tree shape. But the order and type (coalescence or sampling) of the change points are part of the data, and the diagonal entries are no longer $i+1$ in general.

**Theorem.** The map sending a ranked tree shape with $n$ samples and $m$ sampling events to its F matrix is injective: an F matrix that encodes a ranked tree shape encodes exactly one.

## Depends on

- [Ranked labeled history](../ranked-history.md)

## Proof depends on

None.

## Expansion

Reading the columns left to right records, for each interval, how the lineages present then are progressively consumed by later (tipward) branchings. Each coalescence removes exactly one lineage from the set of non-bifurcating lineages in one column. So the tree shape and its ranking can be rebuilt interval by interval from the matrix, which gives injectivity.

## Sources

- J. Kim, N. A. Rosenberg, J. A. Palacios, "Distance metrics for ranked evolutionary trees", Proceedings of the National Academy of Sciences USA 117(46):28876–28886 (2020), Theorem 1, <https://doi.org/10.1073/pnas.1922851117>, PMCID PMC7682335.
