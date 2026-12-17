# Thomassé's 4k^2 kernel for feedback vertex set

Thomassé gave a polynomial-time kernelization for undirected feedback vertex set that reduces any instance with parameter $k$ to an equivalent instance on at most $4k^{2}$ vertices, using reduction rules and the $q$-expansion lemma, a generalization of crown decompositions.

**Theorem (Thomassé, 2010).** Graphs here are finite undirected multigraphs, loops and multiple edges allowed, given by their vertex set and their list of edges (each parallel edge listed separately). A *feedback vertex set* of $G$ is a set $S$ of vertices such that $G - S$ has no cycle (a loop is a cycle of length one and two parallel edges form a cycle of length two). There is an algorithm that, given a graph $G$ and an integer $k \ge 0$, computes in time polynomial in the input length (number of vertices plus number of edges counted with multiplicity, plus the encoding of $k$) a graph $G'$ with at most $\max\{4k^{2}, 1\}$ vertices and an integer $k'$ with $0 \le k' \le k$ such that

$$
G \text{ has a feedback vertex set of size at most } k \iff G' \text{ has a feedback vertex set of size at most } k' .
$$

When the reductions decide the instance, the algorithm outputs a fixed equivalent instance: the empty graph with $k' = 0$ for a yes-instance and a single vertex with a loop and $k' = 0$ for a no-instance (this is the only case using one vertex when $k = 0$). Thus feedback vertex set parameterized by the solution size has a kernel with $O(k^{2})$ vertices.

## Expansion

Standard rules remove vertices of degree at most one, bypass vertices of degree two, delete a vertex with a loop (decreasing $k$), and reduce multiplicities above two to two. A vertex $x$ of high degree is handled by *flowers*: an $x$-flower of order $k+1$ (cycles through $x$ pairwise meeting only at $x$) forces $x$ into every solution of size at most $k$, and by Gallai's theorem on disjoint $A$-paths either such a flower exists or there is a set $X$ of at most $2k$ vertices other than $x$ hitting all cycles through $x$. In the latter case the components of $G - X - x$ attached to $x$ are many, and the *$q$-expansion lemma* (with $q = 2$), proved from Hall's theorem, finds a nonempty $Y \subseteq X$ and components that can be assigned two private components to each vertex of $Y$; this justifies replacing the edges from $x$ to those components by double edges from $x$ to the vertices of $Y$. After exhaustive reduction the degrees are bounded in terms of $k$, and a counting argument using the forest $G - S$ for a hypothetical solution $S$ bounds the number of vertices of a yes-instance by $4k^{2}$, so larger reduced instances are no-instances, for which the fixed no-instance is output.

A formalization needs the elementary reduction rules with their safeness, flowers and Gallai's $A$-path theorem, the $q$-expansion lemma derived from Hall's theorem, the double-edge replacement rule, and the final counting argument.

Key unstated prerequisites needed before this node is ready for formalization:

- Safeness of the degree-$\le 1$, degree-$2$ bypass, loop and multiplicity rules for feedback vertex set in multigraphs.
- Gallai's theorem on $A$-paths, giving either $k+1$ cycles through $x$ pairwise meeting only at $x$ or a hitting set of at most $2k$ further vertices.
- $q$-expansion lemma: in a bipartite graph with parts $A, B$, if $B \ne \emptyset$, $|B| \ge q|A|$ and no vertex of $B$ is isolated (so $A \ne \emptyset$), there are nonempty $A' \subseteq A$ and $B' \subseteq B$ with $N(B') \subseteq A'$ and a $q$-fold matching of $A'$ into $B'$; it follows from Hall's theorem with multiplicities.
- Counting lemma bounding the number of vertices of a reduced yes-instance by $4k^{2}$.

## Depends on

None.

## Proof depends on

- [Nemhauser–Trotter and crown decomposition $2k$-vertex kernel for Vertex Cover](../../../../TheoryOfComputation/fine-grained-complexity/parameterized-treewidth-and-kernelization/nemhauser-trotter-and-crown-linear-kernel-vertex-cover.md)
- [Hall's theorem with multiplicities](../../../../Combinatorics/not-yet-classified/exists-injective-sigma-of-sum-le-card-bi.md)

## Sources

- S. Thomassé, "A $4k^{2}$ kernel for feedback vertex set", ACM Transactions on Algorithms 6(2) (2010), Article 32, 1–8, [https://doi.org/10.1145/1721837.1721848](https://doi.org/10.1145/1721837.1721848) (main theorem, the $4k^{2}$-vertex kernel, stated in Section 1; the reduction rules, the $q$-expansion lemma and the counting argument in the following sections).
