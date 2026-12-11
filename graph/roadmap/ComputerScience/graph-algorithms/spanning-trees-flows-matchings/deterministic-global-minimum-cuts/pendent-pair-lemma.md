# The last vertex of an MA ordering is a minimum cut for the pendent pair

If $(s, t) = (v_{n-1}, v_n)$ is the pendent pair of an MA ordering of a weighted graph (or of a symmetric submodular function $f$), then $\{t\}$ is a minimum $t$-$s$ cut: $f(\{t\}) \le f(X)$ for every $X$ with $t \in X$, $s \notin X$.

## Remarks

The source's claims beyond the statement above. Stoer and Wagner state: "Let $s$ and $t$ be two vertices of a graph $G$. Let $G/\{s, t\}$ be the graph obtained by merging $s$ and $t$. Then a minimum cut of $G$ can be obtained by taking the smaller of a minimum $s$-$t$-cut of $G$ and a minimum cut of $G/\{s, t\}$." (Theorem 2.1), and "Each cut-of-the-phase is a minimum $s$-$t$-cut in the current graph, where $s$ and $t$ are the two vertices added last in the phase." (Lemma 3.1).

## Proof sketch

Stoer and Wagner prove by induction along the ordering that for each prefix the cut of the phase is at most the restriction of any cut separating the current vertex from its predecessor; for symmetric submodular functions, Queyranne's posimodularity argument gives the same inequality.

## Expansion

Statement prerequisites:

- [Maximum adjacency orderings](maximum-adjacency-ordering.md)

## Sources

- M. Stoer and F. Wagner, "A Simple Min-Cut Algorithm", Journal of the ACM 44(4), 1997.
- M. Queyranne, "Minimizing Symmetric Submodular Functions", Mathematical Programming 82, 1998.
