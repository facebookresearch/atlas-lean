# Generic identifiability of 2-tree K3P mixtures

This page concerns mixtures of two phylogenetic trees under the Kimura 3-parameter (K3P) model, the group-based model for the group $\mathbb Z/2\times\mathbb Z/2$. It asks for which numbers of leaves a generic mixture distribution determines the unordered pair of trees underlying it.

**Group-based models.** Let $G$ be a finite abelian group of order $\kappa$ and let $T$ be a rooted binary tree with $n$ leaves labelled $1,\dots,n$. A group-based model gives each edge $e$ of $T$ a transition matrix $M^e$ with entries $M^e_{g,h}=f_e(g-h)$ for some function $f_e:G\to\mathbb R$. In Fourier coordinates $q_{g_1,\dots,g_n}$, indexed by $g_1,\dots,g_n\in G$, its parametrization is monomial: $q_{g_1,\dots,g_n}=\prod_e a^e_{\sum_{i\in A_e}g_i}$ when $\sum_ig_i=0$, and $0$ otherwise. Here $a^e_g$ ($g\in G$) are the Fourier parameters of the edge $e$, and $A_e$ is one side of the split of $e$, that is, the set of leaves in one of the two components of $T$ with $e$ removed. The Cavender–Farris–Neyman (CFN) model is $G=\mathbb Z/2$ and the Kimura 3-parameter (K3P) model is $G=\mathbb Z/2\times\mathbb Z/2$. Let $V_T$ be the Zariski closure of the model on $T$.

**Mixtures.** The 2-tree mixture model on $\{T_1,T_2\}$ is the set of distributions $\pi p_1+(1-\pi)p_2$, with $\pi\in[0,1]$ and $p_i$ in the model on $T_i$. Its closure is the join variety $V_{T_1}\ast V_{T_2}$. The tree parameters are *generically identifiable* if, for every two distinct multisets $\{T_1,T_2\}\ne\{S_1,S_2\}$ of $n$-leaf trees,

$$\dim\big((V_{T_1}\ast V_{T_2})\cap(V_{S_1}\ast V_{S_2})\big)<\min\big(\dim V_{T_1}\ast V_{T_2},\ \dim V_{S_1}\ast V_{S_2}\big),$$

where $\dim$ denotes the dimension of a variety.

**Theorem.** The tree parameters of the 2-tree K3P mixture model are generically identifiable for trees with at least $4$ leaves.

## Depends on

- [Coordinate projection matroid certificate of generic identifiability](coordinate-projection-matroid-certificate-of-generic-identifiability.md)

## Proof depends on

- [Coordinate projection matroid certificate of generic identifiability](coordinate-projection-matroid-certificate-of-generic-identifiability.md)
- [Generic identifiability of 2-tree CFN mixtures](generic-identifiability-of-2-tree-cfn-mixtures.md)

## Expansion

For K3P with $n\ge6$, the argument projects onto the Fourier coordinates indexed by a subgroup $G\cong\mathbb Z/2$ of $\mathbb Z/2\times\mathbb Z/2$. This projection maps each K3P tree variety onto the CFN one. Linear projections commute with joins, so distinct CFN joins force distinct K3P joins. The matroid algorithm certifies the 4-leaf K3P cases directly. The 5-leaf case follows because two distinct multisets of 5-leaf trees remain distinct after restriction to some four leaves.

## Sources

- B. Hollering, S. Sullivant, "Identifiability in phylogenetics using algebraic matroids", arXiv:1909.13754 (2019), <https://doi.org/10.48550/arXiv.1909.13754>. Section 4.3, Theorem 4.7.
