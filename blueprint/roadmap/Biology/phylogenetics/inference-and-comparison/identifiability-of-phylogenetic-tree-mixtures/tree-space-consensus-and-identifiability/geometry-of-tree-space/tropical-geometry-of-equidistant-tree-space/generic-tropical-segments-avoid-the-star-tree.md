# Generic tropical segments avoid the star tree

This page looks at the tropical line segment between two random equidistant trees that have the same fixed height. The page asks how likely it is that this segment passes through the star tree.

**Setting.** An equidistant (ultrametric) phylogenetic tree on $n$ leaves is represented by its vector of pairwise distances $u \in \mathbb R^{e}$, $e = \binom n2$. Here $u_{ij}$ is the distance between leaves $i$ and $j$, and the vector satisfies the ultrametric condition: $\max\{u_{ij},u_{ik},u_{jk}\}$ is attained at least twice. We work in the tropical projective torus $\mathbb R^e/\mathbb R\mathbf 1$, with max-plus arithmetic $a\oplus b = \max\{a,b\}$ and $a\odot b = a+b$. In this torus, $\mathbf 1$ is the all-ones vector, and two vectors that differ by a multiple of $\mathbf 1$ are the same point. The space of ultrametrics $\mathcal U_n$ is the tropicalization of a linear space and is tropically convex. The *tropical line segment* between $x$ and $y$ is

$$\Gamma_{x,y} = \{a_1\odot x \oplus a_2\odot y : a_1,a_2 \in \mathbb R\},$$

where $a\odot x$ adds $a$ to every coordinate of $x$ and $\oplus$ takes the coordinatewise maximum.

**Star tree and random trees.** The *star tree* is the equidistant tree in which all $n$ leaves attach directly to the root. All of its pairwise distances are equal, so its ultrametric is the origin of $\mathbb R^e/\mathbb R\mathbf 1$. An equidistant tree has *height* $h$ when the distance from the root to every leaf is $h$. Fix $h > 0$. The trees $x$ and $y$ are drawn independently from the uniform distribution on equidistant trees on $n$ leaves of height $h$, and each tree is identified with its ultrametric in $\mathcal U_n$.

**Theorem.** For $x,y$ drawn independently and uniformly from equidistant trees of fixed height, $\Gamma_{x,y}$ passes through the star tree with probability zero when $n \ge 5$.

## Sources

- Ruriko Yoshida and Shelby Cox, "Tree Topologies along a Tropical Line Segment", arXiv:2104.09022 (2021), Theorem (label th:uniform), section on computing a tropical line segment, <https://doi.org/10.48550/arXiv.2104.09022>.
