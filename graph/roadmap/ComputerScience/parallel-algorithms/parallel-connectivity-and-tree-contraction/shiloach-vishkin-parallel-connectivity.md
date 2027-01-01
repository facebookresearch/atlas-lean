# Shiloach–Vishkin: $O(\log n)$-time parallel connectivity

Shiloach and Vishkin showed that the connected components of a graph with $n$ vertices and $m$ edges can be computed deterministically in $O(\log n)$ time on an arbitrary-write CRCW PRAM with $O(n + m)$ processors, by alternating shortcutting, conditional hooking of roots onto smaller labels, and hooking of stagnant trees.

**Theorem (Shiloach and Vishkin, 1982).** Consider the CRCW PRAM in which, when several processors write to the same cell in one step, an arbitrary one of them succeeds (the algorithm must be correct for every choice of winners). There is a deterministic algorithm that, given an undirected graph with vertex set $\{1, \dots, n\}$, $n \ge 2$, and $m$ edges as a list of edges, runs in $O(\log n)$ time with $O(n + m)$ processors and terminates with an array $D$ such that, for all vertices $u, v$, $D(u)$ is a vertex of the connected component of $u$, and $D(u) = D(v)$ if and only if $u$ and $v$ lie in the same connected component. The representative $D(u)$ is a common representative of the component chosen by the run; it is not claimed to be independent of the input presentation or of the write winners.

## Expansion

The array $D$ always encodes a forest of rooted trees: $v$ is a root when $D(v) = v$, and every tree is contained in a connected component. Initially $D(v) = v$. Each iteration consists of four synchronous phases, in each of which every processor first reads and then writes, so that conditions are evaluated on the array as it stands at the start of the phase:

1. *shortcut*: $D(v) \leftarrow D(D(v))$ for every $v$;
2. *conditional root hooking*: let $O$ be a copy of $D$; for every edge $\{v, w\}$ and each of its two orientations $(a, b)$, if $O(a) \gt O(b)$ and $O(a)$ is a root ($O(O(a)) = O(a)$), write $D(O(a)) \leftarrow O(b)$;
3. *stagnant root hooking*: call a root $x$ stagnant if its tree was not changed by phases 1 and 2, that is, the vertex set of the tree of $x$ is the same as at the start of the iteration and no vertex of it changed its pointer in phase 1 or phase 2; let $O$ be a copy of $D$; for every edge $\{v, w\}$, if $O(v) \ne O(w)$ and $O(v)$ is a stagnant root, write $D(O(v)) \leftarrow O(w)$, and otherwise, if $O(v)\ne O(w)$ and $O(w)$ is a stagnant root, write $D(O(w)) \leftarrow O(v)$;
4. *shortcut* again.

The iteration is repeated until no pointer changes. Stagnant roots are recognized in $O(1)$ time by marking, in phases 1 and 2, every vertex whose pointer changes and every vertex that becomes the new parent of a root, and then propagating these marks to the roots. Two stagnant trees are never joined by an edge: a tree unchanged by the shortcut of phase 1 is a star, so if stars with roots $x \lt x'$ were joined by an edge $\{v, w\}$ with $v$ in the tree of $x'$, then in phase 2 $O(v) = x' \gt x = O(w)$ and $x'$ is a root, so some write to $D(x')$ takes place, whatever its winner, and the tree of $x'$ changes. Hence phase 3 hooks a stagnant root only onto a vertex of a tree that is not stagnant, and such trees are not modified in phase 3; in particular the two hooks of a two-cycle cannot both be performed. For the four-vertex path with edges $\{1,2\}, \{1,4\}, \{3,4\}$, phase 2 may make $1$ the parent of both $2$ and $4$; the root $1$ then has a changed tree and is not stagnant, the root $3$ is stagnant, and phase 3 makes $1$ the parent of $3$.

Shiloach and Vishkin prove that these rules never create a cycle of pointers, for every resolution of the concurrent writes (the proof is not immediate, because phase 3 can make a vertex the parent of a vertex with a smaller label), that a tree that is not a whole component changes in every iteration, and that a potential based on the heights of the trees decreases by a constant factor per iteration; hence $O(\log n)$ iterations suffice, after which every tree is a star and the trees are exactly the components. Each iteration takes $O(1)$ time with one processor per vertex and per edge. An exhaustive check of all graphs with at most $6$ vertices, over every choice of the winning concurrent writes, finds no cycle and finds the components correctly within $4$ iterations.

Key unstated prerequisites needed before this node is ready for formalization:

- The arbitrary-write CRCW PRAM and the requirement that correctness hold for every resolution of write conflicts.
- Parent-pointer forests, stars, and shortcutting (pointer jumping), which reduces height $h$ to $\lceil h/2\rceil$.
- The forest invariant under conditional root hooking and stagnant root hooking for every resolution of concurrent writes, including the non-adjacency of stagnant trees.
- The potential argument bounding the number of iterations by $O(\log n)$.

## Depends on

- [PRAM program step](../pram-steps-memory-access-legality-and-pointer-ju/pram-prog.md)

## Proof depends on

- [PRAM program step](../pram-steps-memory-access-legality-and-pointer-ju/pram-prog.md)
- [List ranking by pointer jumping](../list-ranking-by-pointer-jumping/list-ranks.md)

## Sources

- Y. Shiloach and U. Vishkin, “An $O(\log n)$ parallel connectivity algorithm”, *Journal of Algorithms* 3(1) (1982), 57–67, [doi:10.1016/0196-6774(82)90008-6](https://doi.org/10.1016/0196-6774(82)90008-6) (main theorem: connected components in $O(\log n)$ time with $O(n+m)$ processors on the CRCW PRAM; the algorithm with conditional hooking, stagnant hooking and shortcutting).
- S. C. Liu and R. E. Tarjan, "Simple concurrent connected components algorithms", *ACM Transactions on Parallel Computing* 9(2) (2022), 1–26, [https://doi.org/10.1145/3543546](https://doi.org/10.1145/3543546) (the related-work section, which gives the formulation of algorithm SV with its phase order and the definition of stagnant roots).
