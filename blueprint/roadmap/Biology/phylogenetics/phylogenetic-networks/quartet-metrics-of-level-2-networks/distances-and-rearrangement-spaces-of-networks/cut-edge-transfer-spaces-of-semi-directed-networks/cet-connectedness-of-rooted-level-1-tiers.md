# CET connectedness of rooted level-1 tiers

This page asks whether cut edge transfer (CET) moves can turn any rooted level-1 network on a leaf set $X$ into any other one with the same number $k$ of reticulations, while every intermediate network stays in (or close to) that tier, and how many moves this takes.

**Setting.** A *rooted binary phylogenetic network* on a leaf set $X$ is an acyclic digraph whose root has in-degree $0$ and out-degree $1$, whose leaves (out-degree $0$, in-degree $1$) are $X$, and whose other vertices are tree vertices (in/out-degree $1/2$) or reticulations ($2/1$); parallel edges are allowed. A rooted network is **level-1** if every cycle of its underlying graph has length at least $3$ and no two cycles share a vertex. Level-1 networks have at most $|X|-1$ reticulations. A rooted network is *almost level-1* if it additionally may have one $2$-cycle, that is, it has at most one $2$-cycle, all its other cycles have length at least $3$, and no two cycles share a vertex.

A **cut edge transfer (CET)** deletes a cut edge $e=(u,v)$ that is not incident with the root and where $u$ is not a reticulation, suppresses $u$, subdivides an edge of the component not containing $v$ (the one containing the root) by a new vertex $u'$, and adds the edge $(u',v)$. On trees, CET is rooted subtree prune and regraft. A *CET sequence of length $m$* is a sequence $N_0,N_1,\ldots,N_m$ of networks on $X$ in which each $N_i$ is obtained from $N_{i-1}$ by one CET. A space is *connected* under CET if any two of its members are joined by a CET sequence staying in the space, and *weakly connected* if this holds with all intermediate networks almost level-1. The *CET distance* of two members is the minimum length of such a sequence, and the *diameter* of the space is the maximum CET distance over all pairs of its members.

**Theorem.** Fix $k\ge0$. If $k\le|X|-2$, the space of rooted level-1 networks on $X$ with exactly $k$ reticulations is connected under CET; if $k=|X|-1$ it is weakly connected. Any two such networks are joined by at most $10|X|+4k$ CETs, so the diameter is $O(|X|+k)$.

## Expansion

Every rooted level-1 network with $k$ reticulations is transformed, using at most $2|X|+2k$ CETs, into a network of *standard shape* (one that differs from a fixed canonical level-1 network with $k$ reticulations, the *standard form*, only by a permutation of leaf labels), and then by at most $3|X|$ further CETs into the standard form itself; reversibility of CET joins any two networks through the standard form. When $k=|X|-1$ there is no spare leaf to move cycles past one another, so one $2$-cycle is temporarily allowed.

## Sources

- Simone Linz and Kristina Wicke, "Exploring spaces of semi-directed level-1 networks", Journal of Mathematical Biology 87 (2023), 70, <https://doi.org/10.1007/s00285-023-02004-5>; numbering as in arXiv:2301.10818: Section 4, Theorem 4.5.
