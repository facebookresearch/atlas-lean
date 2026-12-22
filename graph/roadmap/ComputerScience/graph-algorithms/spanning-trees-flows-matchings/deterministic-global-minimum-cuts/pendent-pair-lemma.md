# The last vertex of an MA ordering is a minimum cut for the pendent pair

If $(s, t) = (v_{n-1}, v_n)$ is the pendent pair of an MA ordering of a weighted graph (or of a symmetric submodular function $f$), then $\{t\}$ is a minimum $t$-$s$ cut: $f(\{t\}) \le f(X)$ for every $X$ with $t \in X$, $s \notin X$.

## Remarks

The source's claims beyond the statement above. Stoer and Wagner's Theorem 2.1: for two vertices $s$ and $t$ of a graph $G$, with $G/\{s, t\}$ the graph in which $s$ and $t$ are merged, the smaller of a minimum $s$-$t$-cut of $G$ and a minimum cut of $G/\{s, t\}$ is a minimum cut of $G$. Their Lemma 3.1: every cut-of-the-phase is a minimum $s$-$t$-cut of the current graph, for $s$ and $t$ the last two vertices added in that phase.

## Proof sketch

Stoer and Wagner prove by induction along the ordering that for each prefix the cut of the phase is at most the restriction of any cut separating the current vertex from its predecessor; for symmetric submodular functions, Queyranne's posimodularity argument gives the same inequality.

## Expansion

Statement prerequisites:

- [Maximum adjacency orderings](maximum-adjacency-ordering.md)

## Sources

- M. Stoer and F. Wagner, "A Simple Min-Cut Algorithm", Journal of the ACM 44(4), 1997.
- M. Queyranne, "Minimizing Symmetric Submodular Functions", Mathematical Programming 82, 1998.
