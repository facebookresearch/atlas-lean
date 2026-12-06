# Binary minimizers of convex leaf depth metaconcepts are the Sackin minimizers

Let $f:\mathbb{R}_{\ge0}\to\mathbb{R}$ be strictly increasing and convex on $\mathbb{R}_{\ge1}$, let $\Phi^{\Delta}_f$ be the [leaf depth metaconcept](leaf-depth-metaconcept.md), and let $h_n=\lceil\log_2 n\rceil$. For every $n\ge1$, a tree $T\in\mathcal{BT}^\ast_n$ minimizes $\Phi^{\Delta}_f$ on $\mathcal{BT}^\ast_n$ if and only if it minimizes the Sackin index there, that is, if and only if $T$ is the fully balanced tree $T^{fb}_{h_n}$ (when $n=2^{h_n}$) or all leaves of $T$ have depth $h_n-1$ or $h_n$. In particular, for $n=2^h$ the fully balanced tree is the unique minimizer.

## Depends on

- [Leaf depth metaconcept](leaf-depth-metaconcept.md)

## Proof depends on

- [Minimal and maximal Sackin index for given numbers of leaves and inner vertices](../sackin-and-colless-building-blocks/sackin-index-with-fixed-numbers-of-inner-vertices/extremal-sackin-index-for-given-leaf-and-inner-vertex-counts.md), with $n-1$ inner vertices, for the binary minimizers of the Sackin index when $n\ge2$.

## Expansion

The reverse cherry move, which takes a cherry from a deep vertex to a strictly shallower leaf, strictly lowers $\Phi^{\Delta}_f$ by the same calculation as in the [maximization](ldm-caterpillar-maximizes-convex.md). So a minimizer uses two consecutive depths, and all such trees share one leaf depth sequence, hence one value. For $n\ge2$, a binary tree has $n-1$ inner vertices. The minimizing construction in the linked Sackin theorem therefore starts with root degree $n-(n-1)+1=2$ and leaf depth $\delta=\lfloor\log_2 n\rfloor$. Its construction gives $T^{fb}_h$ when $n=2^h$ and, otherwise, exactly the binary trees whose leaves have only the depths $h_n-1$ and $h_n$; for $n=1$ there is a single tree. Affine $f$ with positive slope is a special case, see [the affine case](ldm-affine-equivalent-to-sackin.md).

## Sources

- Mareike Fischer, Tom Niklas Hamann, Kristina Wicke, "Metaconcepts of rooted tree balance", *Bulletin of Mathematical Biology* 87(9) (2025), 134, <https://doi.org/10.1007/s11538-025-01509-y> (preprint arXiv:2506.08614), Proposition 3.30 and the last part of its proof (pp. 39–41), using Fischer (2021, Theorem 2) as Lemma 2.6 (p. 9).
