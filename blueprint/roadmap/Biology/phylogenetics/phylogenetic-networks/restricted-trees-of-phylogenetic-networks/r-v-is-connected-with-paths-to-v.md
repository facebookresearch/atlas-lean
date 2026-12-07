# R(v) is connected with paths to v

This page describes the shape of the set $R(v)$ that the closure procedure produces from a vertex $v$ of a rooted acyclic network. It asks how the members of the set are linked to $v$ by directed paths, and whether the set is in one piece.

Let $N=(V,A,r,X)$ be a rooted acyclic $X$-network: a directed graph without loops or multiple arcs, with root $r$ (every vertex is reachable from $r$), whose outdegree-0 vertices (leaves) are identified with the finite set $X$, and in which every vertex has a directed path to some leaf. Write $u \le v$ when there is a directed path from $u$ to $v$; this is a partial order on $V$.

For $v \in V$, the set $R(v)$ is defined by the closure procedure: start with $R_0 = \{v\}$; given $R_i$, adjoin a vertex $u \notin R_i$ having an arc $(u,w)$ with $w \in R_i$ whenever either (a) $u \not\le w'$ for some $w' \in R_i$, or (b) there is an arc $(u',v')$ with $u' \notin R_i$, $u' \neq u$, $v' \in R_i$ and $u \not\le u'$; stop when no vertex can be adjoined, and $R(v)$ is the final set. Here $u \not\le w$ means that there is no directed path from $u$ to $w$. The result does not depend on the order of the additions.

A directed path lies inside a set $W$ when all of its vertices are in $W$. The underlying undirected graph of $N$ has vertex set $V$ and an edge $\{u,v\}$ for each arc $(u,v)$. A set $W \subseteq V$ is connected in it when any two vertices of $W$ are joined by a sequence of vertices of $W$ in which consecutive vertices are joined by an edge.

**Lemma.** For every $v \in V$, every $w \in R(v)$ has a directed path to $v$ inside $R(v)$, and $R(v)$ is connected in the underlying undirected graph.

## Sources

- Stephen J. Willson, Restricted trees: simplifying networks with bottlenecks, arXiv:1005.4956 (2010). <https://doi.org/10.48550/arXiv.1005.4956>. Published version: Bulletin of Mathematical Biology 73(10) (2011), 2322–2338, <https://doi.org/10.1007/s11538-010-9624-2>; the result is Lemma 3.8 of the arXiv version.
