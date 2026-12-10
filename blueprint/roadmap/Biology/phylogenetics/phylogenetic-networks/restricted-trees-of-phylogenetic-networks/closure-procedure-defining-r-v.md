# Closure procedure defining R(v)

This page defines, for a vertex $v$ of a rooted acyclic network, the set $R(v)$. This set is grown from $v$ by repeatedly adjoining outside vertices that have arcs into the current set.

Let $N=(V,A,r,X)$ be a rooted acyclic $X$-network: a directed graph without loops or multiple arcs, with root $r$ (every vertex is reachable from $r$), whose outdegree-0 vertices (leaves) are identified with the finite set $X$, and in which every vertex has a directed path to some leaf. Write $u \le v$ when there is a directed path from $u$ to $v$; this is a partial order on $V$. Write $u \not\le w$ when there is no directed path from $u$ to $w$.

**Definition.** For $v \in V$ define $R(v)$ by the closure procedure: start with $R_0 = \{v\}$; given $R_i$, adjoin a vertex $u \notin R_i$ having an arc $(u,w)$ with $w \in R_i$ whenever either (a) $u \not\le w'$ for some $w' \in R_i$, or (b) there is an arc $(u',v')$ with $u' \notin R_i$, $u' \neq u$, $v' \in R_i$ and $u \not\le u'$; stop when no vertex can be adjoined, and let $R(v)$ be the final set. The result does not depend on the order of the additions.

## Sources

- Stephen J. Willson, Restricted trees: simplifying networks with bottlenecks, arXiv:1005.4956 (2010). <https://doi.org/10.48550/arXiv.1005.4956>. Published version: Bulletin of Mathematical Biology 73(10) (2011), 2322–2338, <https://doi.org/10.1007/s11538-010-9624-2>; the definition is the Algorithm (Smallest restricted set) in Section 3 of the arXiv version, with the remark on its well-definedness that follows it.
