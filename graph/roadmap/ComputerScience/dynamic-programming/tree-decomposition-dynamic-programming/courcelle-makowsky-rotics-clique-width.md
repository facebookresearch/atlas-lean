# Courcelle–Makowsky–Rotics: MSO optimization on bounded clique-width

Courcelle, Makowsky and Rotics show that every optimization problem expressible in monadic second-order logic without edge-set variables is solvable in linear time on graphs of clique-width at most $k$, provided a $k$-expression defining the graph is given.

**Theorem (Courcelle, Makowsky and Rotics, 2000).** Fix an integer $k \ge 1$, a formula $\varphi(X_1, \dots, X_\ell)$ of monadic second-order logic over the vocabulary of graphs with vertices as domain and the adjacency relation (*$\mathrm{MSO}_1$*: quantification over vertices and vertex sets only, no edge-set variables), and integers $a_1, \dots, a_\ell$. Given a graph $G = (V, E)$ by a $k$-expression $\tau$ defining it and a weight function $f \colon V \to \mathbb{Z}$, one can compute

$$
\max\Big\{ \sum_{i=1}^{\ell} a_i \sum_{v \in X_i} f(v) \ :\ X_1, \dots, X_\ell \subseteq V,\ G \models \varphi(X_1, \dots, X_\ell) \Big\}
$$

(or report that no tuple satisfies $\varphi$), and likewise the minimum, deterministically in $O(|\tau|)$ operations, where $|\tau|$ is the length of $\tau$, the constant depends only on $k$, $\varphi$ and $a_1, \dots, a_\ell$, and arithmetic on weights is counted as unit cost. In particular every graph property expressible in $\mathrm{MSO}_1$ is decidable in linear time on graphs given by $k$-expressions.

## Expansion

A $k$-expression builds a vertex-labelled graph from single labelled vertices with three operations: disjoint union, the operation $\eta_{i,j}$ adding all edges between label-$i$ and label-$j$ vertices, and the relabelling $\rho_{i \to j}$. Each operation is a quantifier-free transduction of $k$-labelled graphs, so by a Feferman–Vaught type composition theorem the $\mathrm{MSO}_1$ type of quantifier rank $r$ of the result (with set parameters) is determined by the types of the arguments. There are finitely many such types for fixed $k$ and $r$, so a bottom-up pass over $\tau$ that stores, for every type, the optimum weight of a parameter tuple realizing it computes the answer with constant work per node.

A formalization therefore needs the semantics of $k$-expressions, the finiteness of rank-$r$ $\mathrm{MSO}_1$ types over $k$-labelled graphs, and the composition lemma for disjoint union, edge addition and relabelling.

Key unstated prerequisites needed before this node is ready for formalization:

- $k$-expressions and clique-width: labelled graphs generated from single vertices by disjoint union, $\eta_{i,j}$ and $\rho_{i \to j}$.
- Finiteness of the set of $\mathrm{MSO}_1$ formulas of quantifier rank at most $r$ with $\ell$ free set variables up to logical equivalence.
- The composition lemma: the rank-$r$ type of $G_1 \oplus G_2$, $\eta_{i,j}(G)$ and $\rho_{i \to j}(G)$ is computable from the types of the arguments.
- Optimization over types: maximizing a linear evaluation by storing, per type, the best weight of a realizing tuple.

## Depends on

- [Clique-width at most $k$](../../../GraphTheory/planar-graphs-and-minors/rank-width-and-vertex-minors/has-clique-width-at-most.md)

## Proof depends on

- [Clique-width at most $k$](../../../GraphTheory/planar-graphs-and-minors/rank-width-and-vertex-minors/has-clique-width-at-most.md)

## Sources

- B. Courcelle, J. A. Makowsky and U. Rotics, "Linear Time Solvable Optimization Problems on Graphs of Bounded Clique-Width", Theory of Computing Systems 33(2) (2000), 125–150, [https://doi.org/10.1007/s002249910009](https://doi.org/10.1007/s002249910009) (main result, as stated in the abstract: linear-time solvability of $\mathrm{MSO}_1$ optimization problems on graphs of clique-width at most $k$ given by $k$-expressions).
