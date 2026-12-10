# Bounded search tree for vertex cover

For a finite simple undirected graph $G$ with $n$ vertices and $m$ edges and a nonnegative integer budget $k$, endpoint branching decides whether $G$ has a vertex cover of size at most $k$ and returns such a cover on success. With explicit vertex and edge lists and the usual unit costs for graph-list operations and budget arithmetic, it takes $O(2^k(n+m+1))$ time. The added constant accounts for the empty graph; for $n+m>0$ this is $O(2^k(n+m))$.

## Expansion

**Decide and recover a witness by induction on the remaining budget.** In a call on $(H,b)$, return the empty residual cover when $H$ has no edges, even if $b=0$. If an edge remains and $b=0$, report failure. Otherwise $b>0$: choose an edge $uv$ and try the two calls on $(H-u,b-1)$ and $(H-v,b-1)$, where deletion also removes the incident edges. Inductively, each call succeeds exactly when its graph has a cover within its budget and returns a witness in that case. Every feasible cover of $H$ contains at least one of $u,v$. For an endpoint it contains, deleting that endpoint from the cover leaves a witness for the corresponding child within budget $b-1$. Conversely, a successful child witness lifts by adjoining the deleted endpoint exactly once: it was absent from the child graph, and adding it covers all the edges removed with it. If both children fail, no feasible cover of $H$ exists.

**Count the work.** The search tree is binary with depth at most $k$, so it makes at most $2^{k+1}-1$ calls, including internal nodes. Each call can check for an edge and prepare the at most two filtered child lists in $O(n+m+1)$ time, since the residual lists are no larger than the original ones. To avoid repeatedly copying a cover, retain the chosen endpoints on the successful path and materialize the cover once; the deleted endpoints are distinct, so the output takes at most $O(n+1)$ time to materialize. This gives the stated time bound without any preprocessing assumption.

An executable treatment needs graph representations and size measures for the proof, and an algorithm cost model to state the time bound.

## Sources

- R. G. Downey and M. R. Fellows, *Parameterized Complexity*, Springer, 1999
- M. Cygan et al., [*Parameterized Algorithms*](https://doi.org/10.1007/978-3-319-21275-3), Springer, 2015, Chapter 1, printed pp. 5–6, Figure 1.2 and the adjacent algorithm and running-time paragraphs. The call count above includes internal nodes, and the time bound uses the original input sizes without preprocessing.
