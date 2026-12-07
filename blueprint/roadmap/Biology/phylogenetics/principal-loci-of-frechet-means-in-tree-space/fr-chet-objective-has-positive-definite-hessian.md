# Fréchet objective has positive definite Hessian

This page concerns the second-order behaviour of the weighted sum of squared BHV distances from a fully resolved tree to $k+1$ fixed vertex trees. The sum is taken as a function of the tree's internal edge lengths, on a region of an orthant where the combinatorics of the geodesics to the vertex trees do not change.

**Setting.** Let $\mathcal T$ be the BHV space of rooted phylogenetic trees with edge lengths on a fixed leaf set (pendant edges dropped). It is a union of nonnegative orthants $\mathbb{R}_{\ge0}^{m}$, one per fully resolved topology, glued along faces. Here $m$ is the number of internal edges of a fully resolved tree, and the coordinates of a tree in its orthant are its internal edge lengths. With the induced geodesic metric $d$, the space $\mathcal T$ is CAT(0), so geodesics are unique. Fix vertex trees $T_0,\dots,T_k \in \mathcal T$ and weights $w$ in the simplex $\Delta_k = \{w \in \mathbb{R}_{\ge0}^{k+1} : \sum_i w_i = 1\}$.

The *support* of a geodesic is the ordered sequence of disjoint pairs $(A_1,B_1),\dots,(A_p,B_p)$ of sets of internal splits that the geodesic removes and adds. As the geodesic is traversed, the edges for the splits in $A_1$ contract to length zero and are replaced by edges for the splits in $B_1$. Then the edges for $A_2$ are replaced by edges for $B_2$, and so on. Fix a fully resolved orthant $\mathcal O$. A *support region* is a set of $T \in \mathcal O$ on which the support of the geodesic from $T$ to a given vertex tree is constant. A *mutual support region* is an intersection of the interiors of support regions, one for each vertex tree. On the boundaries of support regions, the gradient of the squared distance is continuous but need not be differentiable.

**Lemma.** Within any mutual support region in a fully resolved orthant, the matrix of second derivatives of $T \mapsto \sum_i w_i d(T,T_i)^2$ with respect to the internal edge lengths is positive definite.

## Depends on

- [BHV tree space is CAT(0)](../splits-and-quartets/tree-spaces-and-split-systems/phylogenetic-tree-space/tree-space-is-cat0.md)

## Proof depends on

- [BHV tree space is CAT(0)](../splits-and-quartets/tree-spaces-and-split-systems/phylogenetic-tree-space/tree-space-is-cat0.md)

## Expansion

Within a support region, the squared distance from $T$ to $T_i$ is a fixed smooth function of the edge lengths of $T$. It is a sum of squared Euclidean norms of blocks of edge lengths, with constants determined by $T_i$, and it is continuously differentiable across the whole orthant.

## Sources

- T. M. W. Nye, X. Tang, G. Weyenberg, R. Yoshida, "Principal component analysis and the locus of the Fréchet mean in the space of phylogenetic trees", Biometrika (2017), Section 3.3, Lemma 2, <https://doi.org/10.1093/biomet/asx047>, PMCID PMC5793493.
