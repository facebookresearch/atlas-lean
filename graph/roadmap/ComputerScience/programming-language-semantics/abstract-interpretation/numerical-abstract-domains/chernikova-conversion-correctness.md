# Correctness of Motzkin–Chernikova double-description conversion

Incrementally intersecting a pointed polyhedral cone given by its minimal set of extreme rays with one linear halfspace retains non-negative rays and replaces adjacent opposite-sign pairs by their positive combinations on the bounding hyperplane, yielding the exact minimal extreme rays of the intersection.

Let $\mathbb{K} \in \{\mathbb{Q}, \mathbb{R}\}$ and $d \ge 1$. Consider a *pointed* finitely generated polyhedral cone $K = \{y \in \mathbb{K}^d \mid M y \ge 0\} = \mathrm{cone}(G)$ (containing no lines, as obtained from the homogenization $\{(\xi, x) \in \mathbb{K}^{n+1} \mid \xi \ge 0,\; A x \le \xi b\}$ of a [convex polyhedron](convex-polyhedra-double-description-domain.md) after factoring out its lineality space), where $M$ is a constraint matrix and $G \subset \mathbb{K}^d \setminus \{0\}$ is a **minimal (irredundant) set of extreme rays** of $K$ (containing one representative per extreme ray and no positive scalar duplicates or redundant conic combinations).

Let $h = \{y \in \mathbb{K}^d \mid a^T y \ge 0\}$ be a linear halfspace ($a \in \mathbb{K}^d$). Partition $G$ into

$$
G^+ = \{g \in G \mid a^T g > 0\}, \qquad G^0 = \{g \in G \mid a^T g = 0\}, \qquad G^- = \{g \in G \mid a^T g < 0\}.
$$

For each pair $(g^+, g^-) \in G^+ \times G^-$, define the positive combination

$$
g(g^+, g^-) = (a^T g^+)\, g^- - (a^T g^-)\, g^+,
$$

which satisfies $a^T g(g^+, g^-) = 0$ and $g(g^+, g^-) \in K \cap h$ (since $a^T g^+ > 0$ and $-a^T g^- > 0$). Using the active-constraint sets $Z(g) = \{i \mid (M g)_i = 0\}$, let $G_{\mathrm{new}}$ consist of all $g(g^+, g^-)$ for pairs $(g^+, g^-) \in G^+ \times G^-$ satisfying the combinatorial adjacency test: no third ray $r \in G \setminus \{g^+, g^-\}$ obeys $Z(g^+) \cap Z(g^-) \subseteq Z(r)$.

**Theorem.** For a pointed cone $K$ and its minimal set of extreme rays $G$, the set $G' = G^+ \cup G^0 \cup G_{\mathrm{new}}$ is a minimal set of extreme rays of $K \cap h$, and in particular $\mathrm{cone}(G') = K \cap h$. When $K$ has a nontrivial lineality space $L$, Gaussian elimination first reduces $L$ against $a^T y = 0$ (producing at most one new extreme ray when $a^T \ell \neq 0$ for some $\ell \in L$) before running the pointed step on the quotient cone. By polarity, the dual pass converts generators into constraints.

## Depends on

- [Convex polyhedra abstract domain and double description](convex-polyhedra-double-description-domain.md)
- [Minkowski–Weyl decomposition theorem for polyhedra](../../../../Combinatorics/polytopes-simplicial-complexes/polyhedral-combinatorics-and-linear-programming/minkowski-weyl-polyhedron-decomposition.md)

## Proof depends on

- [Convex polyhedra abstract domain and double description](convex-polyhedra-double-description-domain.md)
- [Minkowski–Weyl decomposition theorem for polyhedra](../../../../Combinatorics/polytopes-simplicial-complexes/polyhedral-combinatorics-and-linear-programming/minkowski-weyl-polyhedron-decomposition.md)
- [Fourier–Motzkin elimination](../../../../Combinatorics/polytopes-simplicial-complexes/polyhedral-combinatorics-and-linear-programming/fourier-motzkin-elimination.md)

## Sources

- N. V. Chernikova, "Algorithm for finding a general formula for the non-negative solutions of a system of linear inequalities", *USSR Computational Mathematics and Mathematical Physics* 5(2):228–233, 1965, <https://doi.org/10.1016/0041-5553(65)90045-5>
- K. Fukuda and A. Prodon, "Double description method revisited", *Combinatorics and Computer Science*, LNCS 1120, Springer, 1996, pp. 91–111, Section 2, <https://doi.org/10.1007/3-540-61576-8_77>
