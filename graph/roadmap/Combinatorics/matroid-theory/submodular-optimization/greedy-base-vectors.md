# Greedy vectors of a total order lie in the base polytope

Throughout, $V$ is a finite set, $f$ a submodular set function on $V$, so $f(Y) + f(Z) \ge f(Y \cap Z) + f(Y \cup Z)$ for all $Y, Z \subseteq V$, normalised by $f(\emptyset) = 0$ and given by a value-giving oracle, and $x(U) = \sum_{v \in U} x(v)$ for $x \in \mathbb{R}^V$. The **base polytope** is $B_f = \{x \in \mathbb{R}^V : x(U) \le f(U) \text{ for all } U \subseteq V,\ x(V) = f(V)\}$. For a total order $\prec$ on $V$ and $v \in V$, write $v_\prec = \{u \in V : u \prec v\}$ and define the **greedy vector** $b^\prec$ by $b^\prec(v) = f(v_\prec \cup \{v\}) - f(v_\prec)$. A **lower ideal** of $\prec$ is a set $U$ with $u \in U$ and $w \prec u$ implying $w \in U$.

For every total order $\prec$ the greedy vector $b^\prec$ lies in $B_f$, and $b^\prec(U) = f(U)$ for every lower ideal $U$ of $\prec$.

The proof needs no geometry: $b^\prec(U) \le f(U)$ follows by induction on $|U|$. For $U \ne \emptyset$ let $v$ be the $\prec$-largest element of $U$; submodularity applied to $U$ and $v_\prec$ gives $f(U) \ge f(U \setminus \{v\}) + f(v_\prec \cup \{v\}) - f(v_\prec)$, and the induction hypothesis bounds the right-hand side below by $b^\prec(U \setminus \{v\}) + b^\prec(v) = b^\prec(U)$.

## Depends on

- [Polymatroids and submodular base polyhedra](../matroid-polytopes-and-polymatroids/polymatroid-and-base-polyhedron.md), for the base polyhedron of a submodular function.

## Informally uses

- [Edmonds' polymatroid greedy theorem](../matroid-polytopes-and-polymatroids/edmonds-polymatroid-greedy-theorem.md), whose first item is the same greedy construction seen from the polymatroid side.

## Proof depends on

The proof is given above.

## Sources

- A. Schrijver, "A combinatorial algorithm minimizing submodular functions in strongly polynomial time", *Journal of Combinatorial Theory, Series B* 80 (2000), 346-355, <https://doi.org/10.1006/jctb.2000.1989>, read in the published version as deposited in the author's institutional repository: §2, pp. 348-349, with the base polytope (3), the greedy vector (6) and the induction that places it in $B_f$.
