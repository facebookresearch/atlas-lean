# Serre's fixed-point lemma for finitely generated groups acting on trees

If two automorphisms $g, h$ of a tree $T$ and their product $gh$ each fix a vertex, then $g$ and $h$ share a common fixed vertex; by Helly's property for subtrees, any finitely generated group acting without inversions on a tree in which every element fixes a vertex fixes a global vertex of $T$.

**Theorem (Serre, Ch. I, §6.4–6.5).** Let a group $G$ act without inversions on a tree $T$.

1. (**Two-element fixed-point lemma — Proposition 25.**) If $g, h \in G$ each fix a vertex of $T$ and their product $gh$ also fixes a vertex of $T$, then $\operatorname{Fix}(g) \cap \operatorname{Fix}(h) \ne \emptyset$. (More generally, if $\operatorname{Fix}(g) \cap \operatorname{Fix}(h) = \emptyset$ and $d = d(\operatorname{Fix}(g), \operatorname{Fix}(h)) > 0$, then $gh$ is hyperbolic with translation length $\ell(gh) = 2d > 0$.)
2. (**Finitely generated elliptic actions — Proposition 26 and Corollary 2.**) If $G$ is **finitely generated** and every element $g \in G$ fixes a vertex of $T$ (equivalently, every element $g$ in a finite generating set $S$ and every pairwise product $s_i s_j$ fixes a vertex), then $G$ fixes a global vertex of $T$: $\operatorname{Fix}(G) \ne \emptyset$.

**Sharpness of finite generation.** For any strictly increasing union $G = \bigcup_{n=1}^\infty G_n$ of subgroups, $G$ acts without inversions on the tree with vertex set $\bigsqcup_n G/G_n$, whose quotient is a ray, so that every individual element fixes a vertex while $G$ has no global fixed point.

**Proof outline.** For (1), if $\operatorname{Fix}(g)$ and $\operatorname{Fix}(h)$ are disjoint subtrees of $T$, let $[u, v]$ be the unique shortest bridge between them ($u \in \operatorname{Fix}(g)$, $v \in \operatorname{Fix}(h)$, length $d \ge 1$). Since $g$ fixes $u$ and maps $v$ to $g(v)$ with $[u, v] \cap [u, g(v)] = \{u\}$ (otherwise the first edge of $[u, v]$ would be fixed by $g$), while $h^{-1}$ fixes $v$ and maps $u$ to $h^{-1}(u)$ with $[v, u] \cap [v, h^{-1}(u)] = \{v\}$, the product $gh$ sends the geodesic segment $[h^{-1}(u), v]$ of length $d$ onto $[u, g(v)]$, showing $d(v, gh(v)) = 2d$ and that $gh$ translates along the bi-infinite axis $\bigcup_{n \in \mathbb{Z}} (gh)^n([v, gh(v)])$ with translation length $\ell(gh) = 2d > 0$, contradicting that $gh$ fixes a vertex. For (2), proceed by induction on the number of generators $k$ of $S = \{s_1, \dots, s_k\}$, applying (1) to show pairwise intersections $\operatorname{Fix}(s_i) \cap \operatorname{Fix}(s_j)$ are nonempty and using the Helly property of subtrees of a tree (any finite family of pairwise intersecting subtrees has nonempty total intersection).

## Depends on

- [Classification of tree automorphisms: elliptic versus hyperbolic](tree-automorphism-classification.md)
- [Serre graphs and inversion-free group actions on trees](serre-graph-and-inversion-free-action.md)
- [Finitely generated group](../../presentations-and-decision-problems/finite-generation-and-presentation/generators-and-relations/finitely-generated-group.md)

## Proof depends on

- [Classification of tree automorphisms: elliptic versus hyperbolic](tree-automorphism-classification.md)
- [Serre graphs and inversion-free group actions on trees](serre-graph-and-inversion-free-action.md)

## Sources

- Jean-Pierre Serre, *Trees*, Springer Monographs in Mathematics, Springer, 2003, [DOI 10.1007/978-3-642-61856-7](https://doi.org/10.1007/978-3-642-61856-7), Chapter I, Section 6.4 (Proposition 25) and Section 6.5 (Proposition 26 and Corollary 2).
