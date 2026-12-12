# Topological Symmetry Groups of Complete Graphs

A finite group arises as the orientation-preserving topological symmetry group of some embedding of some complete graph in the 3-sphere exactly when it is cyclic, dihedral, a subgroup of $D_m \times D_m$ with $m$ odd, or one of $A_4$, $S_4$, $A_5$.

For $n \ge 1$ let $K_n$ be the complete graph on $n$ vertices and let $\Gamma \subset S^3$ be a tame embedding of $K_n$. The orientation-preserving topological symmetry group $\mathrm{TSG}_+(\Gamma)$ is the subgroup of $\mathrm{Aut}(K_n) \cong S_n$ consisting of the automorphisms induced by orientation-preserving homeomorphisms $h$ of $S^3$ with $h(\Gamma) = \Gamma$. Here $D_m$ denotes the dihedral group of order $2m$ (with $D_1 \cong \mathbb{Z}_2$ and $D_2 \cong \mathbb{Z}_2 \times \mathbb{Z}_2$), $\mathbb{Z}_m$ the cyclic group of order $m$, and $A_4$, $S_4$, $A_5$ the alternating and symmetric groups of the indicated degrees.

**Theorem.** A finite group $H$ is isomorphic to $\mathrm{TSG}_+(\Gamma)$ for some $n \ge 1$ and some embedding $\Gamma$ of $K_n$ in $S^3$ if and only if $H$ is isomorphic to one of the following: a finite cyclic group $\mathbb{Z}_m$ with $m \ge 1$, a dihedral group $D_m$ with $m \ge 1$, a subgroup of $D_m \times D_m$ for some odd $m \ge 1$, or one of $A_4$, $S_4$, $A_5$.

## Context

Complete graphs model maximally connected molecular frameworks and cage compounds, and this theorem lists every symmetry group that such a framework can display in some flexible conformation. It shows that, unlike rigid point groups, topological symmetry groups of complete graphs avoid most finite subgroups of the rotation group of the 3-sphere.

## Depends on

None.

## Proof depends on

- [Topological Symmetry Groups of 3-Connected Embedded Graphs](flapan-naimi-pommersheim-tamvakis-tsg.md)

## Expansion

For $n \ge 4$, $K_n$ is $3$-connected, so after re-embedding $\mathrm{TSG}_+(\Gamma)$ is induced by an isomorphic finite group $\mathcal{G}$ of orientation-preserving diffeomorphisms of $S^3$ preserving an embedding of $K_n$; small $n$ are checked directly. By geometrization of finite group actions, $\mathcal{G}$ is conjugate to a subgroup of $SO(4)$. One then uses Smith theory: fixed-point sets of nontrivial elements are empty or circles, and since every pair of vertices of $K_n$ is joined by an edge, the fixed circles and the vertex orbits are tightly constrained, which rules out every finite subgroup of $SO(4)$ outside the list and forces the odd-order condition in the product case. Conversely, each group on the list is realized by an explicit symmetric embedding of a suitable $K_n$, with vertices placed on orbits of an isometric action on $S^3$ and edges added equivariantly, then knotted locally so that no extra symmetries survive. Prerequisites are the re-embedding theorem for $3$-connected graphs, the classification of finite subgroups of $SO(4)$, Smith theory for periodic maps of $S^3$, and the equivariant edge-adding and local-knotting constructions.

## Sources

- [E. Flapan, R. Naimi, H. Tamvakis, Topological symmetry groups of complete graphs in the 3-sphere, Journal of the London Mathematical Society 73 (2006) 237-251](https://doi.org/10.1112/S0024610705022490)
