# F-matrix encoding and metrics on ranked tree shapes

**Ranked tree shapes.** A ranked tree shape $T^R$ with $n$ leaves is a rooted binary unlabeled tree together with a total order of its $n-1$ internal (coalescence) nodes in time. For isochronous sampling at time $u_n = 0$, let $u_{n-1} < \dots < u_1$ be the coalescence times, with time increasing towards the root.

**F matrix.** The F matrix of $T^R$ is the $(n-1)\times(n-1)$ lower-triangular integer matrix with $F_{i,j} = 0$ for $i < j$ and, for $1 \le j \le i$,

$$F_{i,j} = \#\{\text{lineages extant in } (u_{j+1}, u_j) \text{ that do not bifurcate anywhere in } (u_{i+1}, u_j)\}.$$

In particular $F_{i,i} = i+1$, the number of lineages in the $i$-th interval.

**Heterochronous sampling.** If the $n$ leaves are sampled at $m$ distinct sampling events, let $0 = u_{n+m-1} < u_{n+m-2} < \dots < u_1$ be the $n+m-1$ ordered change points of $T^R$: the $n-1$ coalescence times and the $m$ sampling times, at each of which the number of branches changes by a coalescence or by a sampling event. The F matrix is then the $(n+m-2)\times(n+m-2)$ lower-triangular integer matrix with $F_{i,j} = 0$ for $i < j$ and, for $1 \le j \le i$,

$$F_{i,j} = \#\{\text{lineages extant in } (u_{j+1}, u_j) \text{ that neither bifurcate nor become extinct anywhere in } (u_{i+1}, u_j)\},$$

where, traversing forward in time (tipward), a lineage becomes extinct when it ends in a sample at a sampling event. Branch lengths and the values of the change points do not enter the ranked tree shape, but the order and type (coalescence or sampling) of the change points are part of the data, and the diagonal entries are no longer $i+1$ in general.

**Theorem (unique encoding).** Fix the numbers $n$ of leaves and $m$ of sampling events. The map sending a ranked tree shape to its F matrix is injective: an F matrix that encodes a ranked tree shape encodes exactly one. For two [ranked labeled histories](../ranked-history.md) of $n$ genes sampled at the same time, the F matrices agree if and only if a single permutation of the genes carries the ancestral partition at every step of one history to the corresponding partition of the other. Each block of a partition consists of the genes descending from one lineage.

The counts $n,m$ range over the natural numbers. There are no shapes unless $1 \le m \le n$. For $n=m=1$ there is just one leaf, sampled at time zero, and the matrix is empty. The labeled-history equivalence also includes $n=0$, with no steps, partitions or matrix entries.

**Metrics.** For two ranked tree shapes with the same $n$ and $m$, write $r=n+m-2$ and denote their F matrices by $F^{(1)}, F^{(2)}$. Define

$$d_1(T_1^R, T_2^R) = \sum_{i=1}^r \sum_{j=1}^i \big|F^{(1)}_{i,j} - F^{(2)}_{i,j}\big|, \qquad d_2(T_1^R, T_2^R) = \Big(\sum_{i=1}^r \sum_{j=1}^i \big(F^{(1)}_{i,j} - F^{(2)}_{i,j}\big)^2\Big)^{1/2}.$$

For ranked genealogies $g^R$ (with branch lengths) with $n$ samples and $m$ sampling events, the $(n+m-2)\times(n+m-2)$ weight matrix $W_{i,j} = u_j - u_{i+1}$ for $j \le i$ (and $0$ otherwise), over the change points $u_{n+m-1} < \dots < u_1$, records the duration of the time span from change point $i+1$ to $j$, and the weighted distances $d_1^w, d_2^w$ replace $F_{i,j}$ by $F_{i,j}W_{i,j}$. The distances $d_1$ and $d_2$ are metrics on ranked tree shapes. The weighted distances $d_1^w$ and $d_2^w$ are pseudometrics on ranked genealogies (nonnegative, symmetric, zero on equal arguments and satisfying the triangle inequality), and metrics on isochronous ranked genealogies ($m = 1$).

**Summary statistics.** Let $T_1,\dots,T_s$ be a finite sample in a set $X$, with repetitions allowed, and let $d:X\times X\to\mathbb R$ be any function. If $s>0$, the $L_2$-medoid set

$$\operatorname*{arg\,min}_{T\in\{T_1,\dots,T_s\}} \sum_{k=1}^s d(T,T_k)^2$$

is nonempty. For ranked tree shapes with $d=d_1$ or $d=d_2$, a medoid measures center and the corresponding mean squared distance measures dispersion.

## Expansion

Moving from the most recent interval towards the root, an increase in the diagonal count records the addition of sampled leaves; a decrease by one records a merger. At a merger, the change in the number of lineages shared with each earlier interval counts how many of the two merging lineages were present in that interval. This determines when each of the pair first appeared, up to exchange. Distinct lineages still present that first appeared together are single leaves sampled together, so swapping them preserves the history so far.

The distances are the $L_1$ and $L_2$ distances between vectors of lower-triangular entries. For shapes, injectivity gives separation. For isochronous genealogies, dividing each weighted diagonal entry by $i+1$ recovers the corresponding interval length. These lengths determine the change points and hence all the positive weights on and below the diagonal, so the weighted matrix also determines the F matrix.

## Remarks

The source's claims beyond the statement above. Kim, Rosenberg and Palacios assert that both weighted distances are metrics on ranked genealogies with the same numbers of leaves and sampling events (Proposition 2; SI Appendix, Section 2, p. 3). The appendix tries to prove separation by recovering the change-point times from the first column of the weighted matrix. This can fail when neither child of the root persists to the most recent interval, even for isochronous genealogies. The appendix does not settle separation for heterochronous genealogies.

## Sources

- J. Kim, N. A. Rosenberg, J. A. Palacios, "Distance metrics for ranked evolutionary trees", Proceedings of the National Academy of Sciences USA 117(46):28876–28886 (2020), Theorem 1, Eqs 1–5, Proposition 2 and SI Appendix, Section 2, <https://doi.org/10.1073/pnas.1922851117>, PMCID PMC7682335.
