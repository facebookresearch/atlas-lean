# Binary minimizers of convex leaf depth metaconcepts are the Sackin minimizers

Let $f:\mathbb{R}_{\ge0}\to\mathbb{R}$ be strictly increasing and convex on $\mathbb{R}_{\ge1}$, let $\Phi^{\Delta}_f$ be the [leaf depth metaconcept](leaf-depth-metaconcept.md), and let $h_n=\lceil\log_2 n\rceil$. For every $n\ge1$, a tree $T\in\mathcal{BT}^\ast_n$ minimizes $\Phi^{\Delta}_f$ on $\mathcal{BT}^\ast_n$ if and only if it minimizes the Sackin index there, that is, if and only if $T$ is the fully balanced tree $T^{fb}_{h_n}$ (when $n=2^{h_n}$) or all leaves of $T$ have depth $h_n-1$ or $h_n$. In particular, for $n=2^h$ the fully balanced tree is the unique minimizer, and for every $n\ge1$ both the [greedy-from-the-bottom tree](leaf-depth-metaconcept.md) $T^{gfb}_n$ and the maximally balanced tree $T^{mb}_n$ minimize $\Phi^{\Delta}_f$ on $\mathcal{BT}^\ast_n$.

## Depends on

- [Leaf depth metaconcept](leaf-depth-metaconcept.md)

## Proof depends on

- [Minimal and maximal Sackin index for given numbers of leaves and inner vertices](../sackin-and-colless-building-blocks/sackin-index-with-fixed-numbers-of-inner-vertices/extremal-sackin-index-for-given-leaf-and-inner-vertex-counts.md), with $n-1$ inner vertices, for the binary minimizers of the Sackin index when $n\ge2$.
- [Subtree-size profile of the GFB tree](../greedy-from-the-bottom-trees/subtree-size-profile-of-the-gfb-tree.md), for the lemma that $T^{gfb}_n$ is Fill's complete tree.
- [Minimum Colless index](../tree-balance-indices/minimum-colless-index.md), for the attainment of the minimum Colless index by $T^{mb}_n$.
- [Minimal Colless trees have minimum Sackin index](../tree-balance-indices/minimal-colless-trees-minimize-the-sackin-index.md), for the Sackin minimality of $T^{mb}_n$.

## Expansion

The reverse cherry move, which takes a cherry from a deep vertex to a strictly shallower leaf, strictly lowers $\Phi^{\Delta}_f$ by the same calculation as in the [maximization](ldm-caterpillar-maximizes-convex.md). So a minimizer uses two consecutive depths, and all such trees share one leaf depth sequence, hence one value. For $n\ge2$, a binary tree has $n-1$ inner vertices. The minimizing construction in the linked Sackin theorem therefore starts with root degree $n-(n-1)+1=2$ and leaf depth $\delta=\lfloor\log_2 n\rfloor$. Its construction gives $T^{fb}_h$ when $n=2^h$ and, otherwise, exactly the binary trees whose leaves have only the depths $h_n-1$ and $h_n$; for $n=1$ there is a single tree. *The two named minimizers.* For $n=1$ both trees are the one-vertex tree. For $n\ge2$, the linked GFB lemma identifies $T^{gfb}_n$ with Fill's complete tree. That tree is the fully balanced tree with $2^{\lfloor\log_2 n\rfloor}$ leaves in which the first $n-2^{\lfloor\log_2 n\rfloor}<2^{\lfloor\log_2 n\rfloor}$ leaves are replaced by cherries. So $T^{gfb}_n=T^{fb}_h$ when $n=2^h$; otherwise its leaves have exactly the depths $h_n-1$ and $h_n$, and it is a Sackin minimizer. The maximally balanced tree attains the minimum Colless index, and every Colless minimizer minimizes the Sackin index. The source's Remark 2.7 gets both trees from Proposition 2.4, by which both minimize the Colless index, together with the fact that Colless minimizers minimize the Sackin index. It also notes that the greedy-from-the-bottom tree arises by attaching cherries to a fully balanced tree from left to right (p. 12); the complete-tree lemma used above is that construction. Neither tree need be the only minimizer: for $n=6$ they are two distinct minimizers. The hypotheses on $\mathbb{R}_{\ge1}$ are the source's: for $n\ge2$ its $f$ is defined on $\mathbb{R}_{\ge1}$, since the minimal leaf depth is $1$ (Section 2.1, p. 8). Affine $f$ with positive slope is a special case, see [the affine case](ldm-affine-equivalent-to-sackin.md).

## Sources

- Mareike Fischer, Tom Niklas Hamann, Kristina Wicke, "Metaconcepts of rooted tree balance", *Bulletin of Mathematical Biology* 87(9) (2025), 134, <https://doi.org/10.1007/s11538-025-01509-y> (preprint arXiv:2506.08614), Proposition 3.30 and the last part of its proof (pp. 39–41), using Fischer (2021, Theorem 2) as Lemma 2.6, Proposition 2.4 and Remark 2.7 (pp. 9 and 12); domain of $f$, Section 2.1 (p. 8).
