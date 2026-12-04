# Coset complexes of a group with a family of subgroups

Let $G$ be a finite group and $K_0, \dots, K_d$ subgroups of $G$, and label the typed left cosets $(i, gK_i)$ ($g \in G$, $0 \le i \le d$) injectively by natural numbers. The **coset complex** $\mathcal{CC}(G; K_0, \dots, K_d)$ is the simplicial complex, a family of finite sets of labels closed under subsets, whose faces are the subsets of the full faces $\{(i, gK_i) : 0 \le i \le d\}$, for $g \in G$, with the vertices replaced by their labels. Equal cosets of different types are distinct vertices, and the empty set is a face.

## Remarks

Equivalently ([face membership](mem-coset-complex-iff.md)), a set of vertices $\{g_0 K_{i_0}, \dots, g_j K_{i_j}\}$ is a face if and only if one element of $G$ represents a coset at each of its vertices, that is, if and only if it has [distinct types](type-inj-on-face.md) $i_0, \dots, i_j$ and

$$
\bigcap_{\ell = 0}^{j} g_\ell K_{i_\ell} \ne \emptyset.
$$

Kaufman and Oppenheim (*High dimensional expanders and coset geometries*, arXiv:1710.05304v4, Section 1.2) define the coset complex of $G$ and $K_0, \dots, K_n$ as the clique complex of the graph on the cosets $gK_i$ in which $gK_i$ and $g'K_j$ are joined when $i \ne j$ and $gK_i \cap g'K_j \ne \emptyset$; for their subgroup geometry systems, the proof of their Proposition 2.6 shows that a set of cosets is a face exactly when one element of $G$ represents all of them. Here that description is the definition, for any family of subgroups.

The complex is $(d+1)$-partite (coloured by type) and [$d$-dimensional](exists-face-superset-card.md), every face lying in a face of $d + 1$ vertices, and $G$ [acts on it by left multiplication](exists-transitive-action.md), transitively on top faces.

## Sources

- T. Kaufman, I. Oppenheim, "High dimensional expanders and coset geometries", European Journal of Combinatorics 111 (2023), 103696, <https://doi.org/10.1016/j.ejc.2023.103696>; arXiv:1710.05304v4 (Section 1.2, Section 2.2 and the proof of Proposition 2.6). An earlier version appeared as "Construction of new local spectral high dimensional expanders", STOC 2018, 773–786.
- A. Lubotzky, "High dimensional expanders", Proceedings of the ICM (2018), arXiv:1712.02526.
