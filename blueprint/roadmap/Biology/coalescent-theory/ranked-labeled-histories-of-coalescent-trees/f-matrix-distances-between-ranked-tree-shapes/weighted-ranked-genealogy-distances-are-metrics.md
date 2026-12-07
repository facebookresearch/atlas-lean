# Weighted ranked genealogy distances are metrics

This page is about ranked genealogies, which are ranked tree shapes with branch lengths, possibly sampled at several times. It defines two distances between them that weight each F-matrix entry by the time between change points. The page asks whether these weighted distances are metrics.

**Ranked tree shapes and genealogies.** A ranked tree shape $T^R$ with $n$ leaves is a rooted binary unlabeled tree together with a total order of its $n-1$ internal (coalescence) nodes in time. A ranked genealogy $g^R$ is a ranked tree shape equipped with branch lengths.

**Change points and F matrix.** If the $n$ leaves are sampled at $m$ distinct sampling events, let $0 = u_{n+m-1} < u_{n+m-2} < \dots < u_1$ be the $n+m-1$ ordered change points. These are the $n-1$ coalescence times and the $m$ sampling times, with time increasing towards the root. The F matrix of $g^R$ is the $(n+m-2)\times(n+m-2)$ lower-triangular integer matrix of its ranked tree shape. It has $F_{i,j} = 0$ for $i < j$ and, for $1 \le j \le i$,

$$F_{i,j} = \#\{\text{lineages extant in } (u_{j+1}, u_j) \text{ that neither bifurcate nor become extinct anywhere in } (u_{i+1}, u_j)\},$$

where, traversing forward in time (tipward), a lineage becomes extinct when it ends in a sample at a sampling event.

**Weight matrix.** For a ranked genealogy $g^R$ with $n$ samples and $m$ sampling events, the $(n+m-2)\times(n+m-2)$ weight matrix $W_{i,j} = u_j - u_{i+1}$ for $j \le i$ (and $0$ otherwise), over the change points $u_{n+m-1} < \dots < u_1$, records the duration of the time span from change point $i+1$ to $j$.

**Distances.** For F matrices $F^{(1)}, F^{(2)}$ of a common size $r \times r$, the unweighted distances are $d_1 = \sum_{i=1}^r \sum_{j=1}^i |F^{(1)}_{i,j} - F^{(2)}_{i,j}|$ and $d_2 = \big(\sum_{i=1}^r \sum_{j=1}^i (F^{(1)}_{i,j} - F^{(2)}_{i,j})^2\big)^{1/2}$. Let $g_1^R, g_2^R$ be ranked genealogies with F matrices $F^{(1)}, F^{(2)}$ and weight matrices $W^{(1)}, W^{(2)}$, and let $r = n+m-2$. Their weighted distances are

$$d_1^w(g_1^R, g_2^R) = \sum_{i=1}^r \sum_{j=1}^i \big|F^{(1)}_{i,j}W^{(1)}_{i,j} - F^{(2)}_{i,j}W^{(2)}_{i,j}\big|, \qquad d_2^w(g_1^R, g_2^R) = \Big(\sum_{i=1}^r \sum_{j=1}^i \big(F^{(1)}_{i,j}W^{(1)}_{i,j} - F^{(2)}_{i,j}W^{(2)}_{i,j}\big)^2\Big)^{1/2}.$$

**Proposition.** For ranked genealogies $g^R$ with $n$ samples and $m$ sampling events, let the weighted distances $d_1^w, d_2^w$ replace $F_{i,j}$ by $F_{i,j}W_{i,j}$ in $d_1, d_2$, as above. Then $d_1^w$ and $d_2^w$ are metrics.

## Depends on

- [Ranked labeled history](../ranked-history.md)

## Proof depends on

- [Unique F-matrix encoding of ranked tree shapes](unique-f-matrix-encoding-of-ranked-tree-shapes.md)

## Expansion

Compared with the unweighted distances on ranked tree shapes, the weighted version adds sensitivity to coalescence times.

## Sources

- J. Kim, N. A. Rosenberg, J. A. Palacios, "Distance metrics for ranked evolutionary trees", Proceedings of the National Academy of Sciences USA 117(46):28876–28886 (2020), Proposition 2, <https://doi.org/10.1073/pnas.1922851117>, PMCID PMC7682335.
