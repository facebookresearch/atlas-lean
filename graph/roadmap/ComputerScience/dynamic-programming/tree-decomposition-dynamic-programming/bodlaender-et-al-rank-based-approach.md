# Bodlaender–Cygan–Kratsch–Nederlof rank-based approach

The rank-based approach of Bodlaender, Cygan, Kratsch and Nederlof prunes the partial solutions of connectivity dynamic programs to at most $2^{t-1}$ representatives, giving deterministic $c^{\mathrm{tw}} n^{O(1)}$-time algorithms for weighted Steiner Tree and Traveling Salesman on graphs with a given tree decomposition.

**Theorem (Bodlaender, Cygan, Kratsch and Nederlof, 2015).** For a finite set $U$ with $|U| = t \ge 1$, let $\Pi(U)$ be the set of partitions of $U$ and $p \sqcup q$ the finest partition coarser than both $p$ and $q$. For a set $\mathcal{A} \subseteq \Pi(U) \times \mathbb{N}$ of weighted partitions and $q \in \Pi(U)$, let $\mathrm{opt}(q, \mathcal{A}) = \min\{ w : (p, w) \in \mathcal{A},\ p \sqcup q = \{U\}\}$ (with $\min \emptyset = \infty$). There is a deterministic algorithm that, given $\mathcal{A}$, outputs $\mathcal{A}' \subseteq \mathcal{A}$ with

$$
|\mathcal{A}'| \le 2^{t-1} \quad \text{and} \quad \mathrm{opt}(q, \mathcal{A}') = \mathrm{opt}(q, \mathcal{A}) \ \text{ for every } q \in \Pi(U),
$$

using $|\mathcal{A}|\, 2^{(\omega - 1)t}\, t^{O(1)}$ operations, where $\omega$ is the matrix multiplication exponent. As a consequence there is a constant $c$ such that, given an $n$-vertex graph $G$ with edge weights in $\mathbb{N}$ and a tree decomposition of $G$ of width $\mathrm{tw}$ with $N$ nodes, deterministic algorithms solve weighted Steiner Tree (for a given terminal set) and the Traveling Salesman problem (a minimum-weight Hamiltonian cycle) in $c^{\mathrm{tw}} (n + N)^{O(1)}$ operations (and in $c^{\mathrm{tw}} n^{O(1)}$ operations after first converting the decomposition, in time polynomial in $n + N$, into a nice tree decomposition of the same width with $O(n \cdot \mathrm{tw})$ nodes), where additions and comparisons of weights count as single operations, so the bound does not depend on the size of the weights.

## Expansion

Consider the $\Pi(U) \times \Pi(U)$ matrix $M$ with $M[p, q] = 1$ if $p \sqcup q = \{U\}$ and $0$ otherwise. Fix $u_0 \in U$ and index columns of a matrix $C$ by the $2^{t-1}$ cuts $(V_1, V_2)$ of $U$ with $u_0 \in V_1$, setting $C[p, (V_1, V_2)] = 1$ when every block of $p$ lies inside $V_1$ or inside $V_2$. Counting consistent cuts mod 2 shows $M \equiv C C^{\mathsf T} \pmod 2$, because $p \sqcup q$ has $r$ blocks exactly when $2^{r-1}$ cuts are consistent with both. Hence $M$ has rank at most $2^{t-1}$ over $\mathrm{GF}(2)$. Sorting $\mathcal{A}$ by weight and keeping a row basis of the submatrix $C[\mathcal{A}, \cdot]$ chosen greedily from the lightest rows preserves every $\mathrm{opt}(q, \cdot)$: a lighter row set that spans a row $p$ contains some $p'$ with $p' \sqcup q = \{U\}$ whenever $p \sqcup q = \{U\}$. Gaussian elimination with fast matrix multiplication gives the stated cost.

In the dynamic programs over a nice tree decomposition, a table entry for a bag $B$ is a set of weighted partitions of (a subset of) $B$ recording the connectivity of partial solutions. After every introduce, forget and join step the table is reduced to at most $2^{|B'|-1}$ entries when the set $B' \subseteq B$ of vertices touched by the partial solutions is nonempty, and to at most one entry (the empty partition with its best weight) when $B' = \emptyset$, so in all cases at most $\max\{1, 2^{|B|-1}\}$ entries per subset; each step costs $2^{O(\mathrm{tw})}$ and the whole run $c^{\mathrm{tw}}$ times a polynomial in the number of nodes of the decomposition.

Key unstated prerequisites needed before this node is ready for formalization:

- The partition lattice $\Pi(U)$ and its join $\sqcup$, with $p \sqcup q = \{U\}$ meaning that the union of the two connectivity patterns is connected.
- The cut-matrix factorization $M \equiv C C^{\mathsf T} \pmod 2$, giving $\operatorname{rank}_{\mathrm{GF}(2)} M \le 2^{t-1}$.
- Greedy minimum-weight row bases over $\mathrm{GF}(2)$ computed by fast Gaussian elimination in $O(|\mathcal{A}|\, 2^{(\omega-1)t})$ operations.
- Nice tree decompositions and the operations on weighted partition sets (union, projection, join, insertion) that the dynamic programs apply between reductions.

## Depends on

- [Nice tree decompositions](nice-tree-decomposition.md)
- [Matrix multiplication exponent](../../../TheoryOfComputation/algebraic-complexity/matrix-multiplication-exponent/matrix-multiplication-exponent.md)

## Proof depends on

- [Nice tree decompositions](nice-tree-decomposition.md)
- [Matrix multiplication exponent](../../../TheoryOfComputation/algebraic-complexity/matrix-multiplication-exponent/matrix-multiplication-exponent.md)

## Sources

- H. L. Bodlaender, M. Cygan, S. Kratsch and J. Nederlof, "Deterministic single exponential time algorithms for connectivity problems parameterized by treewidth", Information and Computation 243 (2015), 86–111, [https://doi.org/10.1016/j.ic.2014.12.008](https://doi.org/10.1016/j.ic.2014.12.008) (main theorem on the reduce operation for weighted partitions, and its applications to Steiner Tree and Traveling Salesman, stated in Section 1 and proved in the section on the rank-based approach).
