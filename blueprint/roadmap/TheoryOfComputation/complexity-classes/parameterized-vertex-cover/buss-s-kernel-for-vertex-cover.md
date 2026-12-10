# Buss's kernel for vertex cover

Given a finite simple undirected graph $G$ and a nonnegative integer budget $k$, start with current budget $b=k$. Repeatedly delete isolated vertices without changing $b$, or delete a vertex whose degree in the current graph is greater than $b$, recording it as forced and decreasing $b$ by one. Reject if $b<0$. When neither deletion applies, reject if the residual graph has more than $b^2$ edges. Every rejection means that $G$ has no vertex cover of size at most $k$. Otherwise the residual graph has at most $b^2$ edges and $2b^2$ vertices, and it has a vertex cover of size at most $b$ if and only if $G$ has one of size at most $k$.

## Expansion

**Preserve the answer at each step.** In the current graph, a cover omitting a vertex of degree greater than $b$ must contain all its distinct neighbors, which exceeds the current budget. Thus every cover of size at most $b$ contains the forced vertex. Removing it from such a cover leaves a cover of the graph with that vertex deleted, of size at most $b-1$. Conversely, adding it to any cover of the reduced graph of size at most $b-1$ covers every edge of the current graph and uses at most $b$ vertices. An isolated vertex covers no edge, so deleting it preserves the answer at the same budget. To lift a cover of the final graph back to the original graph, add exactly the recorded forced vertices, not the deleted isolates.

**Check the budget and size bound.** Reject a negative budget before applying another rule: no cover has negative size. Equivalently, at budget zero an edgeless graph passes and a graph with any edge is a no-instance, so one can reject before making the budget negative. When the rules stop with $b\ge0$, every vertex has degree at most $b$. A cover of at most $b$ vertices then meets at most $b^2$ edges, by summing its vertices' degrees; double-counting an edge does not harm the upper bound. This justifies the edge rejection. In the residual graph there are no isolates, so each vertex is an endpoint of some edge, giving $|V|\le2|E|\le2b^2$ for its vertex and edge sets.

**Account for preprocessing.** Each reduction deletes a vertex, so there are at most $|V(G)|$ deletions. With an explicit graph representation, even recomputing the current degrees after each deletion and checking the budget and edge bound takes polynomial time. Executable graph representations and size measures are the proof prerequisite for making this complexity argument precise.

## Sources

- J. F. Buss and J. Goldsmith, "Nondeterminism within P", *SIAM Journal on Computing* 22(3):560–572, 1993
- M. Cygan et al., [*Parameterized Algorithms*](https://doi.org/10.1007/978-3-319-21275-3), Springer, 2015, ISBN 978-3-319-21275-3, §2.2.1, pp. 21–22, rules VC.1 and VC.2, Lemma 2.3, and Theorem 2.4. The $2b^2$ vertex bound here is obtained from the residual edge bound and deletion of isolates.
