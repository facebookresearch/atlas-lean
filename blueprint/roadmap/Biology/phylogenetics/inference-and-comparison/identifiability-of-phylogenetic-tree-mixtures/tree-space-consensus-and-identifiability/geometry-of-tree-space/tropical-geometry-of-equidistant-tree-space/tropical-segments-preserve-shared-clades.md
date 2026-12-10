# Tropical segments preserve shared clades

This page looks at two equidistant trees that share a clade, and the clade has the same subtree topology in both trees. The page asks what happens to that clade in the trees that lie along the tropical line segment between the two trees.

**Setting.** An equidistant (ultrametric) phylogenetic tree on the leaf set $X$, with $|X| = n$, is represented by its vector of pairwise distances $u \in \mathbb R^{e}$, $e = \binom n2$. Here $u_{ij}$ is the distance between leaves $i$ and $j$, and the vector satisfies the ultrametric condition: $\max\{u_{ij},u_{ik},u_{jk}\}$ is attained at least twice. We work in the tropical projective torus $\mathbb R^e/\mathbb R\mathbf 1$, with max-plus arithmetic $a\oplus b = \max\{a,b\}$ and $a\odot b = a+b$. In this torus, $\mathbf 1$ is the all-ones vector, and two vectors that differ by a multiple of $\mathbf 1$ are the same point. The space of ultrametrics $\mathcal U_n$ is the tropicalization of a linear space and is tropically convex. The *tropical line segment* between $u$ and $v$ is

$$\Gamma_{u,v} = \{a_1\odot u \oplus a_2\odot v : a_1,a_2 \in \mathbb R\},$$

where $a\odot u$ adds $a$ to every coordinate of $u$ and $\oplus$ takes the coordinatewise maximum. For equidistant trees $T_1, T_2$ with ultrametrics $u, v$, write $\Gamma_{T_1,T_2} = \Gamma_{u,v}$. Because $\mathcal U_n$ is tropically convex, every point of $\Gamma_{T_1,T_2}$ is the ultrametric of an equidistant tree. Such a tree is called a *tree on* $\Gamma_{T_1,T_2}$.

**Clades.** A leaf set $X_0 \subset X$ is a *clade* of an equidistant tree $T$ when $X_0$ is exactly the set of leaves below some node of $T$. The *subtree topology* of $X_0$ is the tree topology of the subtree of $T$ on $X_0$, that is, of the equidistant tree with ultrametric $(u_{ij})_{i,j \in X_0}$. A tree topology is a rooted, leaf-labelled shape without branch lengths.

**Theorem.** Let $T_1, T_2$ be equidistant trees on the leaf set $X$. If a leaf set $X_0$ forms a clade in both equidistant trees $T_1$ and $T_2$, with the same subtree topology, then $X_0$ is a clade with that same topology in every tree on $\Gamma_{T_1,T_2}$.

## Expansion

Clade preservation is proved by tracking, coordinate by coordinate, which of the two endpoints realizes the maximum on each piece of the segment. The proof then checks the ultrametric three-point conditions for the leaves in $X_0$.

## Sources

- Ruriko Yoshida and Shelby Cox, "Tree Topologies along a Tropical Line Segment", arXiv:2104.09022 (2021), Theorem (label same_tree_topology2), Section "Tree Topologies along a Tropical Line Segment", <https://doi.org/10.48550/arXiv.2104.09022>.
