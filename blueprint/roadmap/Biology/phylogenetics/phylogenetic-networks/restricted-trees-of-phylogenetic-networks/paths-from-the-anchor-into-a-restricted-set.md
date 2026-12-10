# Paths from the anchor into a restricted set

This page concerns a restricted set of a rooted acyclic network that does not contain the root. It asks how each member of the set can be reached from the set's anchor, which is the single outside vertex from which arcs enter the set.

Let $N=(V,A,r,X)$ be a rooted acyclic $X$-network: a directed graph without loops or multiple arcs, with root $r$ (every vertex is reachable from $r$), whose outdegree-0 vertices (leaves) are identified with the finite set $X$, and in which every vertex has a directed path to some leaf. Write $u \le v$ when there is a directed path from $u$ to $v$; this is a partial order on $V$.

A nonempty set $B \subseteq V$ with $r \notin B$ is **restricted** if there is a unique vertex $w' \notin B$ such that some arc $(w',b)$ has $b \in B$, and every arc $(w,b)$ with $w \notin B$, $b \in B$ has $w = w'$; this $w'$ is the **anchor** $\mathrm{Anc}(B)$. A set $B$ containing $r$ is restricted if no arc enters $B$ from outside.

**Lemma.** For a restricted set $B$, if $r \notin B$ then every $b \in B$ is reached from $\mathrm{Anc}(B)$ by a directed path all of whose vertices after the first lie in $B$.

## Expansion

A restricted set is a bottleneck: everything entering it passes through its anchor.

## Sources

- Stephen J. Willson, Restricted trees: simplifying networks with bottlenecks, arXiv:1005.4956 (2010). <https://doi.org/10.48550/arXiv.1005.4956>. Published version: Bulletin of Mathematical Biology 73(10) (2011), 2322–2338, <https://doi.org/10.1007/s11538-010-9624-2>; the result is Lemma 3.2 of the arXiv version.
