# Tropical segment from a tree to the star tree

This page looks at the tropical line segment that joins one equidistant tree to the star tree. The page asks how this segment can be described through the trees that come from the given tree and its speciation times.

**Setting.** An equidistant (ultrametric) phylogenetic tree on $n$ leaves is represented by its vector of pairwise distances $u \in \mathbb R^{e}$, $e = \binom n2$. Here $u_{ij}$ is the distance between leaves $i$ and $j$, and the vector satisfies the ultrametric condition: $\max\{u_{ij},u_{ik},u_{jk}\}$ is attained at least twice. We work in the tropical projective torus $\mathbb R^e/\mathbb R\mathbf 1$, with max-plus arithmetic $a\oplus b = \max\{a,b\}$ and $a\odot b = a+b$. In this torus, $\mathbf 1$ is the all-ones vector, and two vectors that differ by a multiple of $\mathbf 1$ are the same point. The space of ultrametrics $\mathcal U_n$ is the tropicalization of a linear space and is tropically convex. The *tropical line segment* between $u$ and $v$ is

$$\Gamma_{u,v} = \{a_1\odot u \oplus a_2\odot v : a_1,a_2 \in \mathbb R\},$$

where $a\odot u$ adds $a$ to every coordinate of $u$ and $\oplus$ takes the coordinatewise maximum. The segment is a concatenation of ordinary line segments. The tropical segment from a tree $T$ to a tree $T'$ is the tropical line segment between their ultrametrics.

**Star tree and speciation times.** The *star tree* is the equidistant tree in which all $n$ leaves attach directly to the root. All of its pairwise distances are equal, so its ultrametric is the origin of $\mathbb R^e/\mathbb R\mathbf 1$. Let $T$ be an equidistant tree with ultrametric $u$. Its distinct *speciation times* $t_1 < \dots < t_k$ are one half of the distinct values of the pairwise distances $u_{ij}$, with $i \ne j$, taken in increasing order. These are the heights of the internal nodes of $T$, measured from the leaves, so $k \le n-1$. For $i = 1,\dots,k$, let $T^i$ be the equidistant tree with ultrametric $\max\{2t_i, u_{jl}\}$ in coordinate $jl$. This tree comes from $T$ when every internal node of height below $t_i$ is raised to height $t_i$, and nodes that meet at that height merge into one. Thus $T^1 = T$, and $T^k$ is the star tree.

**Theorem.** For an equidistant tree $T$ with distinct speciation times $t_1,\dots,t_k$ ($k \le n-1$), the tropical segment from $T$ to the star tree (the origin of $\mathbb R^e/\mathbb R\mathbf 1$) is the concatenation of segments between the ultrametrics of the trees $T^i, T^{i+1}$ obtained by successively collapsing $T$ at its speciation times.

## Sources

- Ruriko Yoshida and Shelby Cox, "Tree Topologies along a Tropical Line Segment", arXiv:2104.09022 (2021), Theorem (label trop_line_seg1), Section "Tree Topologies along a Tropical Line Segment", <https://doi.org/10.48550/arXiv.2104.09022>.
