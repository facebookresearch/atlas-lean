# R(v) is the smallest restricted set containing v

This page compares two kinds of sets in a rooted acyclic network. The first is the set $R(v)$ that the closure procedure produces from a vertex $v$. The second is any other restricted set that contains $v$.

Let $N=(V,A,r,X)$ be a rooted acyclic $X$-network: a directed graph without loops or multiple arcs, with root $r$ (every vertex is reachable from $r$), whose outdegree-0 vertices (leaves) are identified with the finite set $X$, and in which every vertex has a directed path to some leaf. Write $u \le v$ when there is a directed path from $u$ to $v$; this is a partial order on $V$.

A nonempty set $B \subseteq V$ with $r \notin B$ is **restricted** if there is a unique vertex $w' \notin B$ such that some arc $(w',b)$ has $b \in B$, and every arc $(w,b)$ with $w \notin B$, $b \in B$ has $w = w'$; this $w'$ is the **anchor** $\mathrm{Anc}(B)$. A set $B$ containing $r$ is restricted if no arc enters $B$ from outside.

For $v \in V$, the set $R(v)$ is defined by the closure procedure: start with $R_0 = \{v\}$; given $R_i$, adjoin a vertex $u \notin R_i$ having an arc $(u,w)$ with $w \in R_i$ whenever either (a) $u \not\le w'$ for some $w' \in R_i$, or (b) there is an arc $(u',v')$ with $u' \notin R_i$, $u' \neq u$, $v' \in R_i$ and $u \not\le u'$; stop when no vertex can be adjoined, and $R(v)$ is the final set. Here $u \not\le w$ means that there is no directed path from $u$ to $w$. The result does not depend on the order of the additions.

**Theorem.** For every $v \in V$, every restricted set containing $v$ contains $R(v)$, so $R(v)$ is the smallest restricted set containing $v$.

## Expansion

The closure procedure only adjoins vertices that any restricted set containing the current set must already contain (an outside entry vertex that is not below every member, or one of two distinct entry vertices, cannot be the anchor), which gives minimality.

## Sources

- Stephen J. Willson, Restricted trees: simplifying networks with bottlenecks, arXiv:1005.4956 (2010). <https://doi.org/10.48550/arXiv.1005.4956>. Published version: Bulletin of Mathematical Biology 73(10) (2011), 2322–2338, <https://doi.org/10.1007/s11538-010-9624-2>; the result is Theorem 3.6 of the arXiv version.
