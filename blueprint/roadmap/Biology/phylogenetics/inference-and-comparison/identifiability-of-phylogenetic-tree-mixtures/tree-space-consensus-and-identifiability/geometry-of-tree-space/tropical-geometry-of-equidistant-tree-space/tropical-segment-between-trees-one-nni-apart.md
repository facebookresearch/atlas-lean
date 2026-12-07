# Tropical segment between trees one NNI apart

This page looks at two equidistant trees whose topologies differ by a single nearest-neighbour interchange. The page asks which tree topologies occur along the tropical line segment between the two trees.

**Setting.** An equidistant (ultrametric) phylogenetic tree on the leaf set $X$, with $|X| = n$, is represented by its vector of pairwise distances $u \in \mathbb R^{e}$, $e = \binom n2$. Here $u_{ij}$ is the distance between leaves $i$ and $j$, and the vector satisfies the ultrametric condition: $\max\{u_{ij},u_{ik},u_{jk}\}$ is attained at least twice. We work in the tropical projective torus $\mathbb R^e/\mathbb R\mathbf 1$, with max-plus arithmetic $a\oplus b = \max\{a,b\}$ and $a\odot b = a+b$. In this torus, $\mathbf 1$ is the all-ones vector, and two vectors that differ by a multiple of $\mathbf 1$ are the same point. The space of ultrametrics $\mathcal U_n$ is the tropicalization of a linear space and is tropically convex. The *tropical line segment* between $u$ and $v$ is

$$\Gamma_{u,v} = \{a_1\odot u \oplus a_2\odot v : a_1,a_2 \in \mathbb R\},$$

where $a\odot u$ adds $a$ to every coordinate of $u$ and $\oplus$ takes the coordinatewise maximum. For equidistant trees $T_1, T_2$ with ultrametrics $u, v$, write $\Gamma_{T_1,T_2} = \Gamma_{u,v}$. Because $\mathcal U_n$ is tropically convex, every point of $\Gamma_{T_1,T_2}$ is the ultrametric of an equidistant tree. Such a tree is called a *tree on* $\Gamma_{T_1,T_2}$. Its *topology* is its rooted, leaf-labelled shape without branch lengths.

**Nearest-neighbour interchange.** For rooted trees, a *nearest-neighbour interchange* (NNI) works on three pairwise disjoint leaf sets $X_1, X_2, X_3$. Each of these sets is a clade, and their union $X_1 \cup X_2 \cup X_3$ is a clade, possibly the whole tree, in which two of the three sets are joined below the third. The NNI changes which two of the sets are joined and leaves the rest of the topology unchanged. Two topologies differ by one NNI when one such move turns one topology into the other. A tree has the topology of $T_1$ *possibly with zero-length branches* when it comes from a tree with the topology of $T_1$ in which some internal branches have length zero.

**Theorem.** Let $T_1, T_2$ be equidistant trees on the leaf set $X$. If the topologies of $T_1$ and $T_2$ differ by one nearest-neighbour interchange, every tree on $\Gamma_{T_1,T_2}$ has the topology of $T_1$ or of $T_2$, possibly with zero-length branches.

## Expansion

The NNI statement is proved by tracking, coordinate by coordinate, which of the two endpoints realizes the maximum on each piece of the segment. The proof then checks the ultrametric three-point conditions for the subtrees involved in the NNI.

## Sources

- Ruriko Yoshida and Shelby Cox, "Tree Topologies along a Tropical Line Segment", arXiv:2104.09022 (2021), Theorem (label th:nni1), Section "Tree Topologies along a Tropical Line Segment", <https://doi.org/10.48550/arXiv.2104.09022>.
