# Ancestry-dominance lemma for dominator trees

This page relates the two dominator trees of a possibly cyclic $s$-$t$ graph. When one vertex is an ancestor of another at a known distance in the $s$-dominator tree, it asks what the $t$-dominator tree then says about the dominance between the two vertices.

**Setting.** An $s$-$t$ graph $G=(V,E)$ is a directed graph without parallel edges (self-loops allowed) with a unique source $s$ and unique sink $t$, in which every vertex is reachable from $s$ and can reach $t$; it may contain cycles. A path is a sequence of distinct vertices in which each consecutive pair is joined by an edge.

**Dominators.** $u$ *$s$-dominates* $v$ if every $s$-$v$ path contains $u$, and $u$ *$t$-dominates* $v$ if every $v$-$t$ path contains $u$; a *$t$-dominator of $u$* is a vertex that $t$-dominates $u$. The *immediate $s$-dominator* of $v\neq s$ is the vertex $u\neq v$ that $s$-dominates $v$ and is $s$-dominated by every vertex other than $v$ that $s$-dominates $v$; the immediate $t$-dominator is defined in the same way. Because every vertex lies on an $s$-$t$ walk, $s$ $s$-dominates and $t$ $t$-dominates every vertex, so these relations are represented by the $s$-dominator tree (rooted at $s$, parent = immediate $s$-dominator) and the $t$-dominator tree (rooted at $t$, parent = immediate $t$-dominator). For an integer $k\ge 1$, the *$k$-th ancestor* of a vertex in a tree is the vertex reached by moving $k$ times to the parent. In the $t$-dominator tree this ancestor of $u$ is written $dom_t(u,k)$: $dom_t(u,1)$ is the immediate $t$-dominator of $u$, $dom_t(u,k)=dom_t(dom_t(u,1),k-1)$ for $k>1$, and $dom_t(u,k)=t$ when $k$ exceeds the number of vertices other than $u$ that $t$-dominate $u$.

**Lemma.** Let $G$ be an $s$-$t$ graph, let $u,v\in V$ and let $k\ge 1$ be an integer. If $u$ is the $k$-th ancestor of $v$ in the $s$-dominator tree, then the $k$-th ancestor $dom_t(u,k)$ of $u$ in the $t$-dominator tree $t$-dominates $v$, and $v$ is not a $t$-dominator of $u$ unless $v=dom_t(u,k)$.

## Expansion

The lemma describes how the two dominance relations interact along ancestor chains and is the main tool for the maximality characterization.

## Sources

- F. Sena, A. I. Tomescu, "Fast and flexible flow decompositions in general graphs via dominators", arXiv:2511.19153 (2025), <https://doi.org/10.48550/arXiv.2511.19153>. Section 3, Lemma 1.
