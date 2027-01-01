# Combinatorial strongly polynomial submodular function minimization

Throughout, $V$ is a nonempty finite set (for $V = \emptyset$ the minimiser $\emptyset$ is returned directly), its elements numbered $1, \dots, |V|$ once and for all to break ties, $f$ a submodular set function on $V$, so $f(Y) + f(Z) \ge f(Y \cap Z) + f(Y \cup Z)$ for all $Y, Z \subseteq V$, normalised by $f(\emptyset) = 0$ and given by a value-giving oracle, and $x(U) = \sum_{v \in U} x(v)$ for $x \in \mathbb{R}^V$. The **base polytope** is $B_f = \{x \in \mathbb{R}^V : x(U) \le f(U) \text{ for all } U \subseteq V,\ x(V) = f(V)\}$. For a total order $\prec$ on $V$ and $v \in V$, write $v_\prec = \{u \in V : u \prec v\}$ and define the **greedy vector** $b^\prec$ by $b^\prec(v) = f(v_\prec \cup \{v\}) - f(v_\prec)$. A **lower ideal** of $\prec$ is a set $U$ with $u \in U$ and $w \prec u$ implying $w \in U$.

An arbitrary submodular function can be minimised in strongly polynomial time by combinatorial means, using only value-oracle calls and arithmetic on convex combinations of greedy vectors, with no ellipsoid method and no bound on the magnitude of $f$. Schrijver's algorithm maintains $x \in B_f$ as a convex combination, with positive weights, of at most $|V|$ greedy vectors. In each step it considers, in the union order digraph, the vertices of $N$, the negative coordinates of $x$, that can be reached from $P$, the positive ones. It takes a vertex $t$ among them at maximum distance from $P$, with ties broken as in the [iteration bound](schrijver-iteration-bound.md), and updates the last arc of a shortest path from $P$ to $t$, possibly by zero. It stops at a convex combination for which no vertex of $N$ can be reached from $P$, at which point the set of vertices reaching the negative coordinates is a minimiser. Its iteration count is at most $|V|^6$.

## Depends on

- [Polymatroids and submodular base polyhedra](../matroid-polytopes-and-polymatroids/polymatroid-and-base-polyhedron.md)
- [Edmonds' submodular function minimization duality theorem](edmonds-submodular-minimization-duality.md)

## Proof depends on

- [Greedy vectors of a total order lie in the base polytope](greedy-base-vectors.md)
- [Moving one element forward in a total order](order-swap-subroutine.md)
- [A base with no augmenting path certifies a minimiser](augmenting-path-optimality-certificate.md)
- [The distance-label iteration terminates in polynomially many steps](schrijver-iteration-bound.md)

## Remarks

Schrijver also notes the independent Iwata–Fleischer–Fujishige algorithm (p. 354). That algorithm and Cunningham's framework are the node [Scaling and exchange-capacity routes to submodular minimization](iff-scaling-and-cunningham-framework.md).

## Sources

- A. Schrijver, "A combinatorial algorithm minimizing submodular functions in strongly polynomial time", *Journal of Combinatorial Theory, Series B* 80 (2000), 346-355, <https://doi.org/10.1006/jctb.2000.1989>, read in the published version as deposited in the author's institutional repository: §1, pp. 346-347 (what the algorithm avoids and what it assumes); §2, pp. 348-349; §3, pp. 349-350; §4, pp. 351-352; §5, pp. 352-353; the note on p. 354 recording the simultaneous work of Iwata, Fleischer and Fujishige.
