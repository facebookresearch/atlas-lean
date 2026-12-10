# Head-move diameter bound for network tiers

This page asks how many head moves are needed, at most, to turn one binary phylogenetic network into another with the same number of reticulations and the same leaf labels, that is, how large the head-move diameter of a tier is.

**Setting.** A *binary phylogenetic network* on a leaf set $X$ with $|X|=n\ge 2$ is a directed acyclic graph with one root (indegree $0$, outdegree $1$), $n$ leaves (indegree $1$, outdegree $0$) bijectively labelled by $X$, and all other nodes either split nodes (indegree $1$, outdegree $2$) or reticulations (indegree $2$, outdegree $1$). *Tier-$k$* is the set of such networks with exactly $k$ reticulations.

A *head move* of an edge $e=(u,v)$ to an edge $f$ deletes $e$, subdivides $f$ with a new node $v'$, suppresses the now indegree-1 outdegree-1 node $v$, and adds $(u,v')$; it is allowed only if the result is again a binary phylogenetic network. Head moves preserve the number of reticulations, so they act within each tier. The *head-move diameter* $\Delta_k^{\mathrm{Head}}(n)$ of tier-$k$ is the largest, over all pairs of tier-$k$ networks on the same $n$ labels, of the least number of head moves that turns one into the other.

**Theorem.** For every $k>0$ and any two tier-$k$ networks $N,N'$ on the same $n$ labels, there is a sequence of at most $6n+6k-4$ head moves turning $N$ into $N'$. Hence the head-move diameter $\Delta_k^{\mathrm{Head}}(n)$ of tier-$k$ is $O(n+k)$.

## Expansion

For the diameter bound, both networks are first brought to a common unlabelled shape using at most $4n+6k-4$ moves in total, and two unlabelled-isomorphic tier-$k$ networks differ by at most $2n$ head moves (a relabelling cost).

## Sources

- Remie Janssen, "Heading in the right direction? Using head moves to traverse phylogenetic network space", arXiv:1810.09795: Theorem 5 (diameter bound). <https://doi.org/10.48550/arXiv.1810.09795> Published version: Journal of Graph Algorithms and Applications 25 (2021) 263–310, <https://doi.org/10.7155/jgaa.00559>.
