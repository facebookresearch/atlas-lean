# T-joins and the T-join dominant polyhedron

Let $G=(V,E)$ be a finite loopless undirected multigraph and let $T \subseteq V$.
A set $S \subseteq V$ is [$T$-odd](is-todd.md) if $|S \cap T|$ is odd.
Write $\delta(S)$ for the [cut](../../primal-dual-method-for-constrained-forests/cut-edges.md)
of edges with exactly one endpoint in $S$. Each parallel edge contributes separately
to the sum $y(\delta(S)) = \sum_{e \in \delta(S)} y_e$.
The $T$-join dominant is the polyhedron

$$
P_T^{\uparrow}(G)=\{y \in \mathbb{R}_{\ge 0}^{E} : y(\delta(S)) \ge 1 \ \text{for every}\ T\text{-odd}\ S \subseteq V\}.
$$

The definition allows any $T$, including the empty set. For even $|T|$, a multiset
$J$ of edges of $G$ is a [$T$-join](is-tjoin.md) if the odd-degree vertices of
$(V,J)$ are exactly $T$. [Every $T$-join lies in the dominant](t-join-mem-dominant.md):
the [multiplicity vector](multiplicity-vector.md) of $J$ belongs to $P_T^{\uparrow}(G)$.
When $T$ is the set of odd-degree vertices of a spanning tree, an
[even set](even-card-odd-degree-vertices.md), a $T$-join
is called a [parity correction](is-parity-correction.md) of the tree.

## Sources

- Jack Edmonds, Ellis L. Johnson, "Matching, Euler Tours and the Chinese Postman", Mathematical Programming (1973).
