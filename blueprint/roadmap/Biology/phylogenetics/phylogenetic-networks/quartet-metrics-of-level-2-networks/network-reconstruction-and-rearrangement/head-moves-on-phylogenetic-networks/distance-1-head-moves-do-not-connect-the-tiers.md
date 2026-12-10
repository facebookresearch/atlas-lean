# Distance-1 head moves do not connect the tiers

This page asks whether the most local head moves, those of distance 1, are enough to turn any binary phylogenetic network into any other network with the same number of reticulations and the same leaves.

**Setting.** A *binary phylogenetic network* on a leaf set $X$ with $|X|=n\ge 2$ is a directed acyclic graph with one root (indegree $0$, outdegree $1$), $n$ leaves (indegree $1$, outdegree $0$) bijectively labelled by $X$, and all other nodes either split nodes (indegree $1$, outdegree $2$) or reticulations (indegree $2$, outdegree $1$). *Tier-$k$* is the set of such networks with exactly $k$ reticulations.

A *head move* of an edge $e=(u,v)$ to an edge $f$ deletes $e$, subdivides $f$ with a new node $v'$, suppresses the now indegree-1 outdegree-1 node $v$, and adds $(u,v')$; it is allowed only if the result is again a binary phylogenetic network. It is a *distance-$d$ head move* if, after the subdivision, the undirected distance from $v$ to $v'$ is at most $d+1$. Head moves preserve the number of reticulations, so they act within each tier. Tier-$k$ is *connected* by a kind of move if any two tier-$k$ networks on the same leaf set are joined by a sequence of such moves.

**Proposition.** For $k>0$, distance-1 head moves do not suffice in general to connect tier-$k$.

## Sources

- Remie Janssen, "Heading in the right direction? Using head moves to traverse phylogenetic network space", arXiv:1810.09795: Section 4.1 (Distance-1 is not enough). <https://doi.org/10.48550/arXiv.1810.09795> Published version: Journal of Graph Algorithms and Applications 25 (2021) 263–310, <https://doi.org/10.7155/jgaa.00559>.
