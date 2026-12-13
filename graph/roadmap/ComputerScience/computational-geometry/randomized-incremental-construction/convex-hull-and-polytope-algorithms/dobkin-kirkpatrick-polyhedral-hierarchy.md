# Dobkin–Kirkpatrick hierarchical representation of convex polyhedra

A three-dimensional convex polytope given with its boundary structure has a nested hierarchy of logarithmically many coarser polytopes of total linear size, built in linear time by deleting independent sets of low-degree vertices; it lets the separation of two preprocessed polytopes be found in polylogarithmic time.

**Theorem (Dobkin and Kirkpatrick, 1990; hierarchy construction as in Chazelle, 1992).** Running times are in the real RAM model (exact arithmetic on real numbers at unit cost), with square roots for distances. Let $P \subset \mathbb{R}^3$ be a compact convex polytope with nonempty interior and $n$ vertices, given by its vertex coordinates and a boundary incidence structure (a doubly connected edge list or equivalent) in which the facets have been triangulated, which takes $O(n)$ time. (i) *Hierarchy.* There are polytopes $P = P_0 \supsetneq P_1 \supsetneq \cdots \supsetneq P_k$ such that for each $i < k$ the vertex set of $P_{i+1}$ is $V(P_i) \setminus I_i$ and $P_{i+1} = \operatorname{conv} V(P_{i+1})$, where $I_i$ is an independent set of vertices of degree at most $12$ in the triangulated boundary graph of $P_i$ with $|I_i| \ge |V(P_i)|/7$; every $P_i$ has nonempty interior, $P_k$ has at most $14$ vertices, $k = O(\log n)$ and $\sum_i |V(P_i)| = O(n)$; the closure of each $P_i \setminus P_{i+1}$ is a union of three-dimensional cones with pairwise disjoint interiors, each with apex at a vertex of $I_i$. The hierarchy, with triangulated boundaries at all levels, is computed in $O(n)$ time. (ii) *Separation.* For two such polytopes $P$ and $Q$, each preprocessed independently in time linear in its number of vertices, the separation $\sigma(P, Q) = \min\{\|p - q\| : p \in P,\ q \in Q\}$ can be determined in $O(\log |V(P)| \cdot \log |V(Q)|)$ time; in particular this decides whether $P \cap Q \ne \emptyset$, which holds exactly when $\sigma(P, Q) = 0$.

The boundary structure is part of the input: from vertex coordinates alone one would first have to compute the convex hull, a different problem. Statement (ii) concerns the value $\sigma(P, Q)$; producing a closest pair or a separating plane as a witness is a by-product of the descent described below but is not part of the statement.

## Expansion

*Hierarchy.* The triangulated boundary of a polytope with $m$ vertices is a maximal planar graph with $3m - 6$ edges; choosing low-degree vertices greedily in order of nondecreasing degree yields an independent set of at least $m/7$ vertices of degree at most $12$ in $O(m)$ time (choosing vertices of degree at most $8$ greedily, as for Kirkpatrick's point location structure, gives at least $m/18$ of them, which works equally). Deleting such a vertex and re-forming the hull is a constant-size local operation on its umbrella of incident facets, and independence makes the order of deletions irrelevant. While more than $14$ vertices remain the next polytope keeps a nonempty interior (otherwise at most two vertices were removed, all others being their neighbours). The geometric decrease $|V(P_{i+1})| \le (6/7)|V(P_i)|$ gives $k = O(\log n)$, linear total size and linear construction time (Lemma 2.1 of Chazelle's paper, which also assembles the levels into one compatible triangulation).

*Separation.* Queries descend the hierarchies from the constant-size top polytopes, maintaining a closest pair (equivalently a pair of parallel supporting planes) between the current approximations. Since $P_{i+1} \subseteq P_i$, refining one level can only decrease the separation, and the new closest feature lies in the cones removed near the old one, so for a point or a plane against one hierarchy each level costs constant time; for two polytopes each refinement step of one hierarchy is combined with a logarithmic search in the other, giving the product of logarithms.

Key unstated prerequisites needed before this node is ready for formalization:

- Low-degree independent sets in maximal planar graphs and their linear-time greedy selection
- Local hull update after deleting an independent set of bounded-degree vertices of a convex polytope
- Monotonicity of the separation under nested approximations and the local update of a closest pair between levels

## Depends on

None.

## Proof depends on

- [Low-degree independent sets in maximal planar graphs](../../point-location/low-degree-independent-sets-in-maximal-planar-graphs.md)

## Sources

- D. P. Dobkin and D. G. Kirkpatrick, "Determining the separation of preprocessed polyhedra — a unified approach", *Automata, Languages and Programming* (ICALP 1990), Lecture Notes in Computer Science 443, Springer, 1990, 400–413, [https://doi.org/10.1007/bfb0032047](https://doi.org/10.1007/bfb0032047) (main separation theorem for independently preprocessed polyhedra, stated in the abstract).
- B. Chazelle, "An optimal algorithm for intersecting three-dimensional convex polyhedra", *SIAM Journal on Computing* 21(4) (1992), 671–696, [https://doi.org/10.1137/0221041](https://doi.org/10.1137/0221041) (Section 2B and Lemma 2.1, construction of the hierarchy).
