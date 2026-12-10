# Pieces of a tropical segment keep one topology

This page looks at the tropical line segment between two ultrametrics as a path through the space of equidistant trees. The segment is made of ordinary straight pieces. The page asks how the tree topology behaves as a point moves along one of these pieces.

**Setting.** An equidistant (ultrametric) phylogenetic tree on $n$ leaves is represented by its vector of pairwise distances $u \in \mathbb R^{e}$, $e = \binom n2$. Here $u_{ij}$ is the distance between leaves $i$ and $j$, and the vector satisfies the ultrametric condition: $\max\{u_{ij},u_{ik},u_{jk}\}$ is attained at least twice. We work in the tropical projective torus $\mathbb R^e/\mathbb R\mathbf 1$, with max-plus arithmetic $a\oplus b = \max\{a,b\}$ and $a\odot b = a+b$. In this torus, $\mathbf 1$ is the all-ones vector, and two vectors that differ by a multiple of $\mathbf 1$ are the same point. The space of ultrametrics $\mathcal U_n$ is the tropicalization of a linear space and is tropically convex. The *tropical line segment* between $u$ and $v$ is

$$\Gamma_{u,v} = \{a_1\odot u \oplus a_2\odot v : a_1,a_2 \in \mathbb R\},$$

where $a\odot u$ adds $a$ to every coordinate of $u$ and $\oplus$ takes the coordinatewise maximum. Because $\mathcal U_n$ is tropically convex, every point of $\Gamma_{u,v}$ is an ultrametric, so it is the vector of pairwise distances of an equidistant tree. The *tree topology* of a point is the rooted, leaf-labelled shape of that tree without branch lengths.

**Pieces.** As $a_1 - a_2$ increases, each coordinate of $a_1\odot u \oplus a_2\odot v$ switches from the value given by $v$ to the value given by $u$ at a *breakpoint*. So $\Gamma_{u,v}$ is a concatenation of at most $e-1$ ordinary line segments. The endpoints of these segments are $u$, $v$ and the *bending points* of $\Gamma_{u,v}$. An *ordinary piece* of $\Gamma_{u,v}$ is one of these line segments without its two endpoints, that is, the set of points strictly between two consecutive breakpoints (its relative interior). The endpoints $u$, $v$ and the bending points belong to no piece. At these points the tree can have zero-length branches, so its topology can be coarser than the topology on an adjacent piece.

**Proposition.** Let $u, v \in \mathcal U_n$. Points on the same ordinary piece of $\Gamma_{u,v}$ have the same tree topology.

## Expansion

A point of $\Gamma_{u,v}$ is the coordinatewise maximum of two translated vectors, $\max\{u + a_1, v + a_2\}$. As $a_1 - a_2$ varies, each coordinate switches from $v$ to $u$ at a breakpoint. Strictly between two consecutive breakpoints, the point moves linearly inside a single cell of the tropical polytope, so its tree topology is fixed. This uses the result, quoted in the source, that two points in the same cell of a tropical polytope spanned by ultrametrics have the same topology. The order of the pairwise distances need not be fixed.

## Sources

- Ruriko Yoshida and Shelby Cox, "Tree Topologies along a Tropical Line Segment", arXiv:2104.09022 (2021), Proposition (label same_tree_topology), section on computing a tropical line segment, <https://doi.org/10.48550/arXiv.2104.09022>.
