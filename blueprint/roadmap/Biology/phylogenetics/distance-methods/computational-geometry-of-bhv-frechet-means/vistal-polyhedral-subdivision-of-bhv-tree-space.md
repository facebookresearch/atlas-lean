# Vistal polyhedral subdivision of BHV tree space

**Setting.** Let $\mathcal{T}_n$ be the BHV space of metric phylogenetic trees on the leaves $0, 1, \dots, n$, each interior split written by its side not containing the leaf $0$. In squared coordinates $\xi_e = x_e^2$, one for each split $e$, the squared tree space $\mathcal{T}_n^2$ is the image of $\mathcal{T}_n$ under coordinatewise squaring. For a set $E$ of pairwise compatible thick splits, the natural orthant is $\mathcal{O}(E) = \{\xi : \xi \ge 0,\ \xi_e = 0 \text{ for } e \notin E\}$, and $E$ is maximal when no larger such set contains it. For a set $A$ of splits write $\|A\|_\xi^2 = \sum_{e \in A} \xi_e$, and $\|A\|_T^2$ for the same sum at the squared coordinates of a tree $T$.

**Supports.** Fix a source tree $T$ and a maximal $E$. Blocks $\mathcal{A} = (A_1,\dots,A_k)$ and $\mathcal{B} = (B_1,\dots,B_k)$ form a positive support when every block is nonempty; the $A_i$ together are the splits of $E$ incompatible with some split of positive length in $T$; the $B_i$ together are the splits of positive length in $T$ incompatible with some split of $E$; the $A_i$ are pairwise disjoint, and so are the $B_i$; and (P1) for $j < i$ every split of $A_i$ is compatible with every split of $B_j$. At $\xi$, strict (P2) requires $\|B_j\|_T^2\,\|A_i\|_\xi^2 < \|B_i\|_T^2\,\|A_j\|_\xi^2$ for $i < j$, and (P3) requires, for each $i$ and all $I \subseteq A_i$, $J \subseteq B_i$ with every split of $I$ compatible with every split of $J$, that $\|J\|_T^2\,\|I\|_\xi^2 \le \|B_i \setminus J\|_T^2\,\|A_i \setminus I\|_\xi^2$, strictly when $I$, $A_i \setminus I$, $J$ and $B_i \setminus J$ are all nonempty.

**Cells.** The vistal facet $\mathcal{V}(T, E; \mathcal{A}, \mathcal{B})$ is the closure of the set of $\xi \in \mathcal{O}(E)$ with $\xi_e > 0$ for $e \in E$ at which $(\mathcal{A}, \mathcal{B})$ is a positive support satisfying strict (P2) and (P3). The **vistal cells** of $T$ are the exposed faces, the empty face included, of the nonempty vistal facets over maximal $E$. For source trees $T^1, \dots, T^r$, the **multivistal cells** are the empty set and the sets $\mathcal{O}(E) \cap V_1 \cap \dots \cap V_r$ for a natural orthant $\mathcal{O}(E)$ and vistal cells $V_\ell$ of $T^\ell$; for $r = 0$ they are the natural orthants and the empty set.

**Subdivision.** A family of subsets of $\mathcal{T}_n^2$ is a vistal subdivision when it is finite; each member is a polyhedral cone (empty, or cut out by finitely many homogeneous linear inequalities); the members cover $\mathcal{T}_n^2$; every exposed face of a member is a member; the intersection of two members is an exposed face of each; and every member lies in some natural orthant.

**Theorem.** For every source tree $T$, the vistal cells of $T$ form a vistal subdivision of $\mathcal{T}_n^2$. For every finite family of source trees $T^1, \dots, T^r$, the empty family included, the multivistal cells form a vistal subdivision of $\mathcal{T}_n^2$.

## Remarks

Background from the source that the linked statement does not cover, on the geodesics of BHV tree space; see [Polynomial-time geodesics in tree space (Owen–Provan)](../../inference-and-comparison/phylogenetic-network-identifiability-and-geometry/polynomial-time-geodesics-in-bhv-tree-space-owen-provan-gtp-algorithm.md).

**Geodesic structure.** For trees $X$ and $T$ with no common splits, the geodesic is described by a support $(\mathcal{A},\mathcal{B}) = ((A_1,\dots,A_k),(B_1,\dots,B_k))$, a partition of the splits of $X$ into $A_1,\dots,A_k$ and of $T$ into $B_1,\dots,B_k$ such that each $A_i \cup B_{j}$ for $i > j$ is compatible (condition (P1)), satisfying the ratio-ordering and minimality conditions (P2)–(P3):

$$
\frac{\|A_1\|}{\|B_1\|} \le \frac{\|A_2\|}{\|B_2\|} \le \cdots \le \frac{\|A_k\|}{\|B_k\|},
$$

with $\|A\|$ the Euclidean norm of the edge lengths of $A$. The geodesic $\gamma(\lambda)$, $0 \le \lambda \le 1$, then has legs

$$
\Gamma^i = \Big\{ \gamma(\lambda) : \frac{\|A_i\|}{\|B_i\|} \le \frac{\lambda}{1-\lambda} < \frac{\|A_{i+1}\|}{\|B_{i+1}\|} \Big\}, \qquad i = 0,\dots,k,
$$

and length $d(X,T) = \big\| (\|A_1\|+\|B_1\|,\dots,\|A_k\|+\|B_k\|) \big\|$.

In the source, a previstal cell is the set of trees $X$ in an orthant for which a given pair $(\mathcal{A}, \mathcal{B})$ is a valid support of the geodesic from $T$ to $X$, and the vistal facets above are their images in squared coordinates. So the combinatorics of all geodesics from a fixed tree, and simultaneously from finitely many fixed trees, is piecewise constant on a polyhedral complex.

## Expansion

In squared coordinates $\|A_i\|^2$ is a linear function, so the ratio inequalities $\|A_i\|^2\|B_{i+1}\|^2 \le \|A_{i+1}\|^2\|B_i\|^2$ are linear in the varying tree's squared edge lengths when the source tree is fixed. One shows that faces of previstal cells are again previstal cells for degenerate supports (Proposition 3.5 and Theorem 3.25), and that two cells meet in a common face, which gives a polyhedral complex. Intersecting the subdivisions for each source tree gives the multivistal subdivision.

## Sources

- Ezra Miller, Megan Owen, J. Scott Provan, "Polyhedral computational geometry for averaging metric phylogenetic trees", *Advances in Applied Mathematics* 68 (2015), 51–91, <https://doi.org/10.1016/j.aam.2015.04.002>.
- The same, preprint arXiv:1211.7046 (2012), <https://doi.org/10.48550/arXiv.1211.7046>. Theorem 1.2, Section 3 (Propositions 3.5–3.6, Theorems 3.25 and 3.30, Corollary 3.34), in the preprint's numbering.
