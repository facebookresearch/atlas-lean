# Fréchet mean locus is flat for simple geodesics

This page concerns the shape of the locus of the weighted Fréchet mean of $k+1$ trees in BHV tree space. It looks at a piece of a fully resolved orthant where the geodesics to the vertex trees keep the same combinatorics, in the case where each of these geodesics contracts one edge at a time.

**Setting.** Let $\mathcal T$ be the BHV space of rooted phylogenetic trees with edge lengths on a fixed leaf set (pendant edges dropped). It is a union of nonnegative orthants $\mathbb{R}_{\ge0}^{m}$, one per fully resolved topology, glued along faces. Here $m$ is the number of internal edges of a fully resolved tree, and the coordinates of a tree in its orthant are its internal edge lengths. With the induced geodesic metric $d$, the space $\mathcal T$ is CAT(0), so geodesics are unique and squared distance is strictly convex along geodesics. For vertex trees $T_0,\dots,T_k \in \mathcal T$ and weights $w$ in the simplex $\Delta_k = \{w \in \mathbb{R}_{\ge0}^{k+1} : \sum_i w_i = 1\}$, the weighted Fréchet mean

$$\mu(w) = \arg\min_{T\in\mathcal T}\ \sum_{i=0}^k w_i\, d(T, T_i)^2$$

exists and is unique. The *locus of the weighted Fréchet mean* is $\mathcal L = \mathcal L(T_0,\dots,T_k) = \{\mu(w) : w \in \Delta_k\}$.

The *support* of a geodesic is the ordered sequence of disjoint pairs $(A_1,B_1),\dots,(A_p,B_p)$ of sets of internal splits that the geodesic removes and adds. As the geodesic is traversed, the edges for the splits in $A_1$ contract to length zero and are replaced by edges for the splits in $B_1$. Then the edges for $A_2$ are replaced by edges for $B_2$, and so on. A geodesic between fully resolved trees is *simple* if at most one edge length contracts to zero at a time as it is traversed. Equivalently, it is simple if each $A_j$ and each $B_j$ has exactly one element. Fix a fully resolved orthant $\mathcal O$. A *support region* is a set of $T \in \mathcal O$ on which the support of the geodesic from $T$ to a given vertex tree is constant. A *mutual support region* is an intersection of the interiors of support regions, one for each vertex tree. Below, $T$ denotes a tree in the mutual support region considered.

**Lemma.** If, on a mutual support region, all geodesics from $T$ to the vertex trees are simple, then $\mathcal L$ restricted to that region is contained in an affine subspace of dimension at most $k$.

## Depends on

- [BHV tree space is CAT(0)](../splits-and-quartets/tree-spaces-and-split-systems/phylogenetic-tree-space/tree-space-is-cat0.md)

## Proof depends on

- [BHV tree space is CAT(0)](../splits-and-quartets/tree-spaces-and-split-systems/phylogenetic-tree-space/tree-space-is-cat0.md)
- [Fréchet objective has positive definite Hessian](fr-chet-objective-has-positive-definite-hessian.md)

## Expansion

Within a support region, the squared distance from $T$ to $T_i$ is a fixed smooth function of the edge lengths of $T$. It is a sum of squared Euclidean norms of blocks of edge lengths, with constants determined by $T_i$, and it is continuously differentiable across the whole orthant. The Fréchet mean is characterized by the stationarity equation $\sum_i w_i\nabla_T d(T,T_i)^2 = 0$. For simple geodesics each block contains a single split, so the gradient is affine in $T$. Solving the stationarity equation then writes each edge length as a linear combination of $w_0,\dots,w_k$, which is an affine image of the simplex.

## Sources

- T. M. W. Nye, X. Tang, G. Weyenberg, R. Yoshida, "Principal component analysis and the locus of the Fréchet mean in the space of phylogenetic trees", Biometrika (2017), Section 3.2, Lemma 1, <https://doi.org/10.1093/biomet/asx047>, PMCID PMC5793493.
