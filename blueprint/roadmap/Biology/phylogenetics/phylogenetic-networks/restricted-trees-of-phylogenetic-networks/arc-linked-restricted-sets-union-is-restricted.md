# Arc-linked restricted sets: union is restricted

This page asks whether two restricted sets of a rooted acyclic network can be merged into one restricted set when an arc joins them, from a vertex of the first set to a vertex of the second set.

Let $N=(V,A,r,X)$ be a rooted acyclic $X$-network: a directed graph without loops or multiple arcs, with root $r$ (every vertex is reachable from $r$), whose outdegree-0 vertices (leaves) are identified with the finite set $X$, and in which every vertex has a directed path to some leaf. Write $u \le v$ when there is a directed path from $u$ to $v$; this is a partial order on $V$.

A nonempty set $B \subseteq V$ with $r \notin B$ is **restricted** if there is a unique vertex $w' \notin B$ such that some arc $(w',b)$ has $b \in B$, and every arc $(w,b)$ with $w \notin B$, $b \in B$ has $w = w'$; this $w'$ is the **anchor** $\mathrm{Anc}(B)$. A set $B$ containing $r$ is restricted if no arc enters $B$ from outside.

**Lemma.** If $B$ and $C$ are restricted and some arc goes from $B$ to $C$, then $B \cup C$ is restricted.

## Sources

- Stephen J. Willson, Restricted trees: simplifying networks with bottlenecks, arXiv:1005.4956 (2010). <https://doi.org/10.48550/arXiv.1005.4956>. Published version: Bulletin of Mathematical Biology 73(10) (2011), 2322–2338, <https://doi.org/10.1007/s11538-010-9624-2>; the result is Lemma 3.4 of the arXiv version.
