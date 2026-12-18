# Relevant minimal siphons via primary decomposition of saturations

For a chemical reaction network $G$ with complexes $y_1, \dots, y_n$ on species $1, \dots, s$ and concentration variables $c_1, \dots, c_s$, Shiu and Sturmfels (2010) define the ideals $T_G = \langle c^{y_i}(c^{y_j} - c^{y_i}) : y_i \to y_j \text{ a reaction}\rangle$, $J_G = \langle c^{y_j} - c^{y_i} : y_i \to y_j \text{ a reaction}\rangle$ and the monomial ideal $M_G = \langle c^{y_1}, \dots, c^{y_n}\rangle$, all taken in the quotient ring $R = \mathbb{Q}[c_1, \dots, c_s]/\langle c_1 c_2 \cdots c_s\rangle$. Their Theorem 3.1, which reads the minimal nonempty [siphons](persistence-of-mass-action-systems/siphons-and-binomial-primary-decomposition/siphon-prime-decomposition/is-siphon.md) of $G$ off the minimal primes of $T_G$ (written $I_G$ there), of $J_G$, and of $M_G$, is stated as [minimal siphons from the binomial ideal `I_G`](persistence-of-mass-action-systems/siphons-and-binomial-primary-decomposition/siphon-prime-decomposition/is-minimal-siphon-iff-ideal-i.md), [minimal siphons from `J_G`](persistence-of-mass-action-systems/siphons-and-binomial-primary-decomposition/siphon-prime-decomposition/is-minimal-siphon-iff-ideal-j.md) and [minimal siphons from the monomial ideal `M_G`](persistence-of-mass-action-systems/siphons-and-binomial-primary-decomposition/siphon-prime-decomposition/is-minimal-siphon-iff-ideal-m.md). Theorem 3.2 of the source describes the relevant, $c^{(0)}$-relevant and $\Omega$-relevant minimal siphons in the same way, as the inclusion-minimal sets $\{i \in [s] : c_i \in P\}$ for $P$ running over the minimal primes in $R$ of the saturations, by ideals that encode the boundary of the cone of conservation relations, of $T_G$ for every network $G$, of $J_G$ when each connected component of $G$ is strongly connected, and of $M_G$ when $G$ is strongly connected (the three rows of the theorem, with the hypotheses the source states after its display (4)).

## Depends on


- [Siphon criterion for persistence](persistence-of-mass-action-systems/siphon-persistence/is-persistent-of-siphon.md)
- [Ideal I](persistence-of-mass-action-systems/siphons-and-binomial-primary-decomposition/siphon-prime-decomposition/ideal-i.md)
- [Ideal J](persistence-of-mass-action-systems/siphons-and-binomial-primary-decomposition/siphon-prime-decomposition/ideal-j.md)
- [Ideal M](persistence-of-mass-action-systems/siphons-and-binomial-primary-decomposition/siphon-prime-decomposition/ideal-m.md)
- [Is Minimal Siphon](persistence-of-mass-action-systems/siphons-and-binomial-primary-decomposition/siphon-prime-decomposition/is-minimal-siphon.md)
- [Stoichiometric relevance of a siphon](persistence-of-mass-action-systems/stoichiometric-siphon-relevance.md)
- [Facet ideal of the conservation cone](persistence-of-mass-action-systems/conservation-cone-facet-ideal.md)
- [Vertex-support ideal of compatibility polyhedra](persistence-of-mass-action-systems/compatibility-vertex-support-ideal.md)
- [Ideal saturation in the coordinate-boundary ring](persistence-of-mass-action-systems/siphon-ideal-saturation.md)

## Proof depends on

- [Minimal siphons from the binomial ideal `I_G`](persistence-of-mass-action-systems/siphons-and-binomial-primary-decomposition/siphon-prime-decomposition/is-minimal-siphon-iff-ideal-i.md)
- [Minimal siphons from `J_G`](persistence-of-mass-action-systems/siphons-and-binomial-primary-decomposition/siphon-prime-decomposition/is-minimal-siphon-iff-ideal-j.md)
- [Minimal siphons from the monomial ideal `M_G`](persistence-of-mass-action-systems/siphons-and-binomial-primary-decomposition/siphon-prime-decomposition/is-minimal-siphon-iff-ideal-m.md)

## Expansion

1. Establish Theorem 3.2 for all nine saturation instances. Show which minimal primes survive saturation and why the inclusion-minimal sets of their species variables give precisely the minimal siphons of the specified relevance. Justify the facet test for $B$, the vertex-support test for $B_{c^{(0)}}$, and the passage to the sum over $c^{(0)}\in\Omega$ for $B_\Omega$. Use $T_G$ for arbitrary networks, $J_G$ when every connected component of the underlying undirected graph is strongly connected as a directed graph, and $M_G$ when the whole reaction graph is strongly connected. In each row, saturate by the images in $R$ of $B$, $B_{c^{(0)}}$, and $B_\Omega$ to obtain the columns for relevance, $c^{(0)}$-relevance, and $\Omega$-relevance, respectively.
2. Establish the equivalence between $\operatorname{Sat}(T_G,B)=R$, absence of relevant siphons, and the existence, for each siphon, of a nonzero nonnegative conservation relation supported inside it (Lemma 3.4 and Theorem 3.5). Derive the absence of boundary steady states in compatibility classes of positive initial conditions, and apply the existing siphon criterion for persistence under its hypotheses.
3. Justify Algorithm 3.6: compute $B$ as the radical of the largest monomial ideal contained in the sum of the stoichiometric lattice ideal and the product ideal. Compute $B_{c^{(0)}}$ as the Alexander dual of the radical of the largest monomial ideal contained in the $c^{(0)}$-weight initial ideal of the conservation lattice ideal. When the compatibility polyhedron is simple, justify taking the radical of that initial ideal directly before Alexander duality.

## Sources

- A. Shiu and B. Sturmfels, Siphons in chemical reaction networks, Bull. Math. Biol. 72 (2010), 1448–1463, Theorem 3.2. <https://arxiv.org/abs/0904.4529>
