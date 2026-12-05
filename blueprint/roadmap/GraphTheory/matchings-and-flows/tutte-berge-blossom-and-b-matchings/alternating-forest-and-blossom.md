# Alternating forests and blossoms

Given a matching $M$ in a finite simple graph, an $M$-alternating forest grows even and odd alternating paths from exposed roots, a blossom is an odd $M$-alternating cycle joined to an exposed vertex by an even stem, and blossom contraction collapses the cycle to a single pseudo-vertex.

Let $G = (V, E)$ be a finite simple undirected graph and let $M \subseteq E$ be a matching.

1. An **$M$-alternating forest** $F$ in $G$ is a forest whose components are rooted at distinct $M$-exposed vertices such that every vertex $v \in V(F)$ at odd distance from its root has degree $2$ in $F$ and is incident to its matching edge in $M$ inside $F$. Vertices at even distance from their root form the **outer** (even) set $A_+(F)$ and those at odd distance form the **inner** (odd) set $A_-(F)$.
2. A **blossom** (or flower) with respect to $M$ consists of:
   - a **stem**: an even-length $M$-alternating path $P$ from an $M$-exposed vertex $r$ to a **base** vertex $b$ (possibly $P$ has length $0$ with $r = b$), and
   - a **blossom cycle** $B$: an odd cycle of length $2k + 1 \ge 3$ sharing only $b$ with $P$, containing $k$ edges of $M$ that cover every vertex of $B$ except $b$.
3. The **blossom contraction** $G / B$ is the simple graph obtained by identifying all vertices of $V(B)$ into a single vertex $v_B$, keeping one edge between $v_B$ and each $u \in V \setminus V(B)$ adjacent to at least one vertex of $V(B)$, and deleting edges inside $V(B)$. The contracted matching $M / B$ in $G / B$ is the image of $\{ e \in M : e \not\subseteq V(B) \}$ under the contraction map (retaining the final matching edge of the stem $P$ incident to $v_B$ when $P$ is nonempty, and leaving $v_B$ exposed when $r = b$).

## Depends on

- [Augmenting path](../berge-s-lemma/is-augmenting-walk.md)

## Proof depends on

None.

## Sources

- J. Edmonds, "Paths, trees, and flowers", *Canadian Journal of Mathematics* 17 (1965), 449–467, §2–3, <https://doi.org/10.4153/CJM-1965-045-4>
- A. Schrijver, *Combinatorial Optimization: Polyhedra and Efficiency*, Vol. A, Algorithms and Combinatorics 24, Springer, 2003, §24.2, pp. 417–420, <https://link.springer.com/book/9783540443896>
