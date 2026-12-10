# Ranked tree shape F-matrix distances are metrics

This page is about two distances between ranked tree shapes with the same number of leaves. Each distance compares the F matrices of the two shapes entry by entry, one in the $L_1$ sense and one in the $L_2$ sense. The page asks whether these distances satisfy the axioms of a metric.

**Ranked tree shapes.** A ranked tree shape $T^R$ with $n$ leaves is a rooted binary unlabeled tree together with a total order of its $n-1$ internal (coalescence) nodes in time. For isochronous sampling at time $u_n = 0$, let $u_{n-1} < \dots < u_1$ be the coalescence times, with time increasing towards the root.

**F matrix.** The F matrix of $T^R$ is the $(n-1)\times(n-1)$ lower-triangular integer matrix with $F_{i,j} = 0$ for $i < j$ and, for $1 \le j \le i$,

$$F_{i,j} = \#\{\text{lineages extant in } (u_{j+1}, u_j) \text{ that do not bifurcate anywhere in } (u_{i+1}, u_j)\}.$$

**Heterochronous sampling.** If the $n$ leaves are sampled at $m$ distinct sampling events, let $0 = u_{n+m-1} < u_{n+m-2} < \dots < u_1$ be the $n+m-1$ ordered change points of $T^R$. These are the $n-1$ coalescence times and the $m$ sampling times. The F matrix is then the $(n+m-2)\times(n+m-2)$ lower-triangular integer matrix with $F_{i,j} = 0$ for $i < j$ and, for $1 \le j \le i$,

$$F_{i,j} = \#\{\text{lineages extant in } (u_{j+1}, u_j) \text{ that neither bifurcate nor become extinct anywhere in } (u_{i+1}, u_j)\},$$

where, traversing forward in time (tipward), a lineage becomes extinct when it ends in a sample at a sampling event.

**Distances.** Let $T_1^R, T_2^R$ be two ranked tree shapes with $n$ leaves whose F matrices $F^{(1)}, F^{(2)}$ have a common size $r \times r$ with $r \ge n-1$. Define

$$d_1(T_1^R, T_2^R) = \sum_{i=1}^r \sum_{j=1}^i \big|F^{(1)}_{i,j} - F^{(2)}_{i,j}\big|, \qquad d_2(T_1^R, T_2^R) = \Big(\sum_{i=1}^r \sum_{j=1}^i \big(F^{(1)}_{i,j} - F^{(2)}_{i,j}\big)^2\Big)^{1/2}.$$

**Theorem.** For ranked tree shapes with F matrices $F^{(1)}, F^{(2)}$ of a common size $r \times r$, $r \ge n-1$, the distances $d_1$ and $d_2$ are metrics.

## Depends on

- [Ranked labeled history](../ranked-history.md)

## Proof depends on

- [Unique F-matrix encoding of ranked tree shapes](unique-f-matrix-encoding-of-ranked-tree-shapes.md)

## Expansion

The distances are the element-wise $L_1$ and $L_2$ norms pulled back through an injective map, so the metric axioms are inherited. The encoding ignores labels and keeps only the time order of coalescences. So it is suited to comparing genealogies of exchangeable samples, for instance posterior samples of coalescent genealogies or trees from different demographic models.

## Sources

- J. Kim, N. A. Rosenberg, J. A. Palacios, "Distance metrics for ranked evolutionary trees", Proceedings of the National Academy of Sciences USA 117(46):28876–28886 (2020), New Approaches section (statement following Eqs. 1–2), <https://doi.org/10.1073/pnas.1922851117>, PMCID PMC7682335.
