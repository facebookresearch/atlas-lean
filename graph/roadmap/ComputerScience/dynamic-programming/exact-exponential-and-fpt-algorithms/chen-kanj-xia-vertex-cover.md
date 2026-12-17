# Chen–Kanj–Xia O(1.2738^k) vertex cover

Chen, Kanj and Xia gave a polynomial-space branching algorithm that decides whether a graph with $n$ vertices has a vertex cover of at most $k$ vertices in $O(1.2738^{k} + kn)$ time, analysing the branching with a refined measure of the instance.

**Theorem (Chen, Kanj and Xia, 2010).** There is a deterministic algorithm that, given a finite simple undirected graph $G$ with $n$ vertices and an integer $k \ge 0$, decides whether $G$ has a vertex cover of at most $k$ vertices (a set $C$ of vertices meeting every edge) and outputs such a cover if one exists, in time

$$
O\bigl(1.2738^{k} + kn\bigr)
$$

on the standard RAM model, using space polynomial in $n$.

## Expansion

The algorithm first applies kernelization (high-degree rule and the Nemhauser–Trotter crown reduction) to reduce to a graph with at most $2k$ vertices in $O(kn)$ time. It then runs a branch-and-reduce search: reduction rules handle vertices of degree at most two (folding a degree-two vertex with non-adjacent neighbours) and dominated vertices, and branching rules pick a vertex of maximum degree and branch on including it or including all its neighbours, with refined rules for degrees $3$ and $4$ (the hardest cases) and special structures such as almost-dominating vertices and cycles of degree-three vertices. The analysis uses a measure combining $k$ with the number of degree-three vertices and amortizes the rules by an "and-or" argument, so each branching vector has branching factor at most $1.2738$, which by the branching-recurrence bound gives $O(1.2738^{k})$ search-tree leaves; the source's accounting of the work per node of the search tree yields the stated total bound.

A formalization needs the kernel to $2k$ vertices, each reduction rule with its correctness (including vertex folding), the branching rules with their branching vectors, and the bound on search trees from branching factors.

Key unstated prerequisites needed before this node is ready for formalization:

- Kernelization for vertex cover to an equivalent instance with at most $2k$ vertices (Nemhauser–Trotter / crown reduction) in $O(kn)$ time after the high-degree rule.
- Vertex folding: a degree-two vertex $v$ with non-adjacent neighbours $u, w$ can be replaced by a single vertex adjacent to $N(u) \cup N(w)$, decreasing $k$ by one.
- Branching on a vertex $v$: either $v$ is in the cover or all of $N(v)$ is, together with the refined degree-$3$ and degree-$4$ case analysis.
- Search-tree size bound: a branching algorithm whose rules all have branching factor at most $c$ has $O(c^{k})$ leaves.

## Depends on

None.

## Proof depends on

- [Nemhauser–Trotter and crown decomposition $2k$-vertex kernel for Vertex Cover](../../../TheoryOfComputation/fine-grained-complexity/parameterized-treewidth-and-kernelization/nemhauser-trotter-and-crown-linear-kernel-vertex-cover.md)
- [Bounded search tree for vertex cover](../../../TheoryOfComputation/complexity-classes/parameterized-vertex-cover/bounded-search-tree-for-vertex-cover.md)
- [Branching-vector bound for search-tree recurrences](branching-recurrence-bound.md)

## Sources

- J. Chen, I. A. Kanj and G. Xia, "Improved upper bounds for vertex cover", Theoretical Computer Science 411(40–42) (2010), 3736–3756, [https://doi.org/10.1016/j.tcs.2010.06.026](https://doi.org/10.1016/j.tcs.2010.06.026) (main result, as stated in the abstract: an $O(1.2738^{k} + kn)$-time polynomial-space parameterized algorithm for vertex cover).
