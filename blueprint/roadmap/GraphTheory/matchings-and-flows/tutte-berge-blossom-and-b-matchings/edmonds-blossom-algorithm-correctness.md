# Correctness and complexity of Edmonds' blossom algorithm

Edmonds' blossom algorithm computes a maximum-cardinality matching in any finite simple graph in $O(|V|^2 |E|)$ time by growing an alternating forest, shrinking blossoms recursively, and expanding augmenting paths, returning a Tutte–Berge certificate when no augmenting path exists.

Let $G = (V, E)$ be a finite simple undirected graph with $n = |V|$ vertices and $m = |E|$ edges. Starting from any matching $M$ (for instance $M = \emptyset$), each search phase grows a maximal $M$-alternating forest $F$ from all $M$-exposed vertices, scanning edges incident to outer vertices $u \in A_+(F)$:

1. If an edge $\{u, w\}$ meets a vertex $w \notin V(F)$ matched to $z$ in $M$, extend $F$ by adding $w$ to $A_-(F)$ and $z$ to $A_+(F)$.
2. If an edge $\{u, w\}$ joins outer vertices in distinct trees of $F$, the unique path in $F \cup \{\{u, w\}\}$ between their roots is an $M$-augmenting path; lift it through all active blossom contractions and augment $M$.
3. If an edge $\{u, w\}$ joins two outer vertices in the same tree of $F$, it closes an $M$-blossom $B$; contract $B$ and continue the search in $G / B$.
4. If no unscanned outer edge remains, terminate and return $M$.

Then the algorithm terminates after at most $\lfloor n / 2 \rfloor$ augmentations, performs at most $O(n)$ blossom contractions per phase, runs in $O(n^2 m)$ time (and $O(n^3)$ with Gabow's implementation), and returns a maximum matching $M$ together with a Tutte–Berge minimizing set $U = A_-(F)$ (after unshrinking blossoms to odd components) certifying optimality.

## Proof idea

Each augmentation increases $|M|$ by $1$, so at most $\lfloor n/2 \rfloor$ phases occur. Each blossom contraction strictly reduces the number of vertices by at least $2$, so at most $\lfloor n/2 \rfloor$ contractions occur in a single phase, each scanning $O(m)$ edges. By Edmonds' blossom contraction theorem, lifting an augmenting path through contractions produces a valid augmenting path in $G$. When step (4) terminates with no augmenting path in the final contracted graph $H$, every outer vertex of $H$ has neighbors only in $A_-(F)$, and unshrinking each contracted outer pseudo-vertex yields a factor-critical (odd) component of $G - A_-(F)$ containing all exposed vertices, attaining equality in the Tutte–Berge formula.

## Depends on

- [Alternating forests and blossoms](alternating-forest-and-blossom.md)
- [Tutte–Berge maximum matching formula](tutte-berge-formula.md)

## Proof depends on

- [Edmonds' blossom contraction theorem](edmonds-blossom-contraction-theorem.md)
- [Berge's lemma](../berge-s-lemma/berge.md)
- [Tutte–Berge maximum matching formula](tutte-berge-formula.md)

## Sources

- J. Edmonds, "Paths, trees, and flowers", *Canadian Journal of Mathematics* 17 (1965), 449–467, <https://doi.org/10.4153/CJM-1965-045-4>
- H. N. Gabow, "An efficient implementation of Edmonds' algorithm for maximum matching on graphs", *Journal of the ACM* 23(2) (1976), 221–234, <https://doi.org/10.1145/321941.321942>
- A. Schrijver, *Combinatorial Optimization: Polyhedra and Efficiency*, Vol. A, Algorithms and Combinatorics 24, Springer, 2003, §24.2, Theorem 24.4, <https://link.springer.com/book/9783540443896>
- B. Korte and J. Vygen, *Combinatorial Optimization: Theory and Algorithms*, 6th ed., Algorithms and Combinatorics 21, Springer, 2018, §10.5, Theorem 10.17, <https://doi.org/10.1007/978-3-662-56039-6>
