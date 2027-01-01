# The maximally balanced tree uniquely minimizes strictly increasing, strictly convex clade size metaconcepts

Let $f:\mathbb{R}_{\ge2}\to\mathbb{R}$ be strictly increasing and strictly convex and let $\Phi^{\mathcal{N}}_f$ be the [clade size metaconcept](clade-size-metaconcept.md). For every $n\ge1$, the maximally balanced tree $T^{mb}_n$ (every inner vertex has two children whose clade sizes differ by at most $1$) is the unique minimizer of $\Phi^{\mathcal{N}}_f$ on $\mathcal{BT}^\ast_n$.

## Expansion

The metaconcept is local: replacing a pending subtree by one with the same number of leaves changes $\Phi^{\mathcal{N}}_f$ by the change on that subtree (the source's Proposition 3.34). In a minimizer, a vertex whose children are an inner vertex and a leaf has a cherry as that inner child, since otherwise swapping the leaf with the larger grandchild subtree strictly lowers the sum because $f$ is strictly increasing (Lemma 3.19). If a vertex has inner children with subtrees $(T_1,T_2)$ and $(T_3,T_4)$, $n_1\ge n_2$, $n_3\ge n_4$ and $n_1>n_3$, then $n_4\ge n_2$, since otherwise swapping $T_2$ and $T_4$ strictly lowers the sum because $f$ is strictly convex (Lemma 3.18). Applied to a lowest unbalanced vertex, these two facts force its balance value to be $1$, a contradiction. Strict convexity cannot simply be dropped: as a derived example, for $f(x)=x$ two binary trees with $6$ leaves minimize. For 2-positive $f$, together with the [caterpillar maximization](csm-caterpillar-maximizes.md), this is the source's Corollary 3.20.

Statement prerequisites:

- [Clade size metaconcept](clade-size-metaconcept.md)

## Sources

- Mareike Fischer, Tom Niklas Hamann, Kristina Wicke, "Metaconcepts of rooted tree balance", *Bulletin of Mathematical Biology* 87(9) (2025), 134, <https://doi.org/10.1007/s11538-025-01509-y> (preprint arXiv:2506.08614), Theorem 3.17 with Lemmas 3.18–3.19 and its proof, adapted by the authors from Mir et al. (2013, Theorem 13) (pp. 33–35).
