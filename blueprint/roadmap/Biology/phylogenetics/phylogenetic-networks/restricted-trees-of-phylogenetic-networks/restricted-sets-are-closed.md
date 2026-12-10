# Restricted sets are closed

This page asks how restricted sets of a rooted acyclic network sit inside its reachability order. The question is whether a vertex that lies on a directed path between two members of a restricted set must itself belong to the set.

Let $N=(V,A,r,X)$ be a rooted acyclic $X$-network: a directed graph without loops or multiple arcs, with root $r$ (every vertex is reachable from $r$), whose outdegree-0 vertices (leaves) are identified with the finite set $X$, and in which every vertex has a directed path to some leaf. Write $u \le v$ when there is a directed path from $u$ to $v$; this is a partial order on $V$. Write $u < v$ when $u \le v$ and $u \neq v$.

A nonempty set $B \subseteq V$ with $r \notin B$ is **restricted** if there is a unique vertex $w' \notin B$ such that some arc $(w',b)$ has $b \in B$, and every arc $(w,b)$ with $w \notin B$, $b \in B$ has $w = w'$; this $w'$ is the **anchor** $\mathrm{Anc}(B)$. A set $B$ containing $r$ is restricted if no arc enters $B$ from outside. A set $B$ is **closed** if $b_1, b_2 \in B$ and $b_1 < v < b_2$ imply $v \in B$.

**Lemma.** Every restricted set is closed.

## Expansion

Closedness follows because a vertex strictly between two members with an arc into the set would be the anchor while also lying below a member, creating a directed cycle.

## Sources

- Stephen J. Willson, Restricted trees: simplifying networks with bottlenecks, arXiv:1005.4956 (2010). <https://doi.org/10.48550/arXiv.1005.4956>. Published version: Bulletin of Mathematical Biology 73(10) (2011), 2322–2338, <https://doi.org/10.1007/s11538-010-9624-2>; the result is Lemma 3.1 of the arXiv version.
