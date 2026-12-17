# Chen–Liu–Lu–O'Sullivan–Razgon FPT directed feedback vertex set

Chen, Liu, Lu, O'Sullivan and Razgon showed that directed feedback vertex set is fixed-parameter tractable: whether at most $k$ vertices meet every directed cycle can be decided in $4^{k} k!\, n^{O(1)}$ time, by iterative compression and an ordered separation problem in acyclic graphs.

**Theorem (Chen, Liu, Lu, O'Sullivan and Razgon, 2008).** A *feedback vertex set* of a finite directed graph $G$ is a set $S$ of vertices such that $G - S$ has no directed cycle (a loop counts as a directed cycle). There is a deterministic algorithm and an absolute constant $c$ such that, given a finite directed graph $G$ with $n$ vertices and an integer $k \ge 0$, the algorithm either outputs a feedback vertex set of $G$ with at most $k$ vertices or correctly reports that none exists, in time

$$
O\bigl(4^{k}\, k!\, n^{c}\bigr) .
$$

In particular, directed feedback vertex set parameterized by $k$ is fixed-parameter tractable.

## Expansion

Iterative compression reduces the problem to its *compression* version: given a feedback vertex set $Z$ of size $k+1$, find one of size at most $k$. Guessing $Z \cap S$ for the unknown solution $S$ ($2^{k+1}$ choices) reduces to finding a solution disjoint from the remaining part $Z'$ of $Z$; since $G - S$ is acyclic, the vertices of $Z'$ appear in some topological order of $G - S$, which is guessed ($|Z'|!$ choices). Splitting each vertex of $Z'$ into a source copy and a sink copy turns the question into a *skew separator* problem in the acyclic graph $G - Z$: find at most $k$ vertices separating the $i$-th source copy from the $j$-th sink copy for all $j \le i$. The skew separator problem is solved in $4^{k} n^{O(1)}$ time by branching on vertices of a minimum separator chosen to be farthest from the sources, in the style of important separators, with a measure combining $k$ and the minimum separator size.

A formalization needs iterative compression for vertex deletion problems on digraphs, the reduction from disjoint compression with a guessed order to skew separation, Menger's theorem for vertex cuts with computation of farthest minimum separators, and the branching analysis.

Key unstated prerequisites needed before this node is ready for formalization:

- Iterative compression: a feedback vertex set problem on $G$ reduces to $n$ compression instances on growing induced subgraphs, each with a given solution of size $k+1$.
- Ordering lemma: if $S$ is disjoint from $Z'$ and $G - S$ is acyclic, then $G - S$ has a topological order in which the vertices of $Z'$ appear in some order, and $S$ is a solution exactly when it separates the split copies accordingly.
- Menger's theorem for vertex cuts in directed graphs and the uniqueness of the minimum separator farthest from the source set.
- Branching lemma for skew separators: some optimal solution contains a vertex of the farthest minimum separator, giving $4^{k}$ branches.

## Depends on

None.

## Proof depends on

- [Iterative compression](iterative-compression.md)
- [Menger's theorem for vertex cuts and internally disjoint paths](../../../GraphTheory/paths-cycles-connectivity/menger-s-theorem/menger-vertex-max-min.md)

## Sources

- J. Chen, Y. Liu, S. Lu, B. O'Sullivan and I. Razgon, "A fixed-parameter algorithm for the directed feedback vertex set problem", Journal of the ACM 55(5) (2008), Article 21, 1–19, [https://doi.org/10.1145/1411509.1411511](https://doi.org/10.1145/1411509.1411511) (main result, as stated in the abstract: an algorithm with running time $4^{k} k!\, n^{O(1)}$).
