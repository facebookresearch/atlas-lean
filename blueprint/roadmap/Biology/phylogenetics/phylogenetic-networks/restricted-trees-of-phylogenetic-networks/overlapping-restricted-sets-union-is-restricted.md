# Overlapping restricted sets: union is restricted

This page asks whether restricted sets of a rooted acyclic network can be merged. The question is whether two restricted sets that share a vertex give a set of vertices, lying in either of them, that is again restricted.

Let $N=(V,A,r,X)$ be a rooted acyclic $X$-network: a directed graph without loops or multiple arcs, with root $r$ (every vertex is reachable from $r$), whose outdegree-0 vertices (leaves) are identified with the finite set $X$, and in which every vertex has a directed path to some leaf. Write $u \le v$ when there is a directed path from $u$ to $v$; this is a partial order on $V$.

A nonempty set $B \subseteq V$ with $r \notin B$ is **restricted** if there is a unique vertex $w' \notin B$ such that some arc $(w',b)$ has $b \in B$, and every arc $(w,b)$ with $w \notin B$, $b \in B$ has $w = w'$; this $w'$ is the **anchor** $\mathrm{Anc}(B)$. A set $B$ containing $r$ is restricted if no arc enters $B$ from outside.

**Theorem.** If $B$ and $C$ are restricted and $B \cap C \neq \emptyset$, then $B \cup C$ is restricted.

## Expansion

For overlapping $B$ and $C$, following a path from $\mathrm{Anc}(B)$ into $B \cap C$ shows that $\mathrm{Anc}(B) \in C$, $\mathrm{Anc}(C) \in B$, or the anchors coincide; in each case one anchor serves the union.

## Sources

- Stephen J. Willson, Restricted trees: simplifying networks with bottlenecks, arXiv:1005.4956 (2010). <https://doi.org/10.48550/arXiv.1005.4956>. Published version: Bulletin of Mathematical Biology 73(10) (2011), 2322–2338, <https://doi.org/10.1007/s11538-010-9624-2>; the result is Theorem 3.3 of the arXiv version.
