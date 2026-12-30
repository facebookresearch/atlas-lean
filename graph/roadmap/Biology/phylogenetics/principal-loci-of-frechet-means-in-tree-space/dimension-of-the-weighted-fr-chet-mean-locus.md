# Dimension of the weighted Fréchet mean locus

This page asks how many dimensions the locus of the weighted Fréchet mean of $k+1$ trees in BHV tree space has. It looks at a region of a fully resolved orthant where the combinatorics of the geodesics to the vertex trees do not change.

**Setting.** Let $\mathcal T$ be the BHV space of rooted phylogenetic trees with edge lengths on a fixed leaf set (pendant edges dropped). It is a union of nonnegative orthants $\mathbb{R}_{\ge0}^{m}$, one per fully resolved topology, glued along faces. Here $m$ is the number of internal edges of a fully resolved tree, and the coordinates of a tree in its orthant are its internal edge lengths. With the induced geodesic metric $d$, the space $\mathcal T$ is CAT(0), so geodesics are unique and squared distance is strictly convex along geodesics. For vertex trees $T_0,\dots,T_k \in \mathcal T$ and weights $w$ in the simplex $\Delta_k = \{w \in \mathbb{R}_{\ge0}^{k+1} : \sum_i w_i = 1\}$, the weighted Fréchet mean

$$\mu(w) = \arg\min_{T\in\mathcal T}\ \sum_{i=0}^k w_i\, d(T, T_i)^2$$

exists and is unique. The *locus of the weighted Fréchet mean* is $\mathcal L = \mathcal L(T_0,\dots,T_k) = \{\mu(w) : w \in \Delta_k\}$.

The *support* of a geodesic is the ordered sequence of disjoint pairs $(A_1,B_1),\dots,(A_p,B_p)$ of sets of internal splits that the geodesic removes and adds. As the geodesic is traversed, the edges for the splits in $A_1$ contract to length zero and are replaced by edges for the splits in $B_1$. Then the edges for $A_2$ are replaced by edges for $B_2$, and so on. Fix a fully resolved orthant $\mathcal O$. A *support region* is a set of $T \in \mathcal O$ on which the support of the geodesic from $T$ to a given vertex tree is constant. A *mutual support region* is an intersection of the interiors of support regions, one for each vertex tree.

**Theorem.** Within any mutual support region in a fully resolved orthant, $\mathcal L$ is a submanifold of dimension at most $\min(k, m)$; provided $k \le m$, for generic vertex trees its dimension is exactly $k$.

The condition $k \le m$ is needed for the following reason. With pendant edges dropped, a mutual support region lies in an orthant of dimension $m$, so the locus there has dimension at most $m$ for every choice of vertex trees. For example, take trees on four leaves and a root, and count the root as a fifth leaf labelled $0$. Then a fully resolved tree has $m = 2$ internal edges, so with $k = 3$ the dimension is at most $2$, not $3$. In general, if the root is counted among the leaves and the leaf set has $N + 1$ labels, then a fully resolved tree has $m = N - 2$ internal edges, so the condition reads $k \le N - 2$. The source's Theorem 1 states the bound as "dimension $k$ or lower" and, for generic vertex trees, exactly $k$, without the condition $k \le m$.

## Depends on

- [BHV tree space is CAT(0)](../splits-and-quartets/tree-spaces-and-split-systems/phylogenetic-tree-space/tree-space-is-cat0.md)

## Proof depends on

- [BHV tree space is CAT(0)](../splits-and-quartets/tree-spaces-and-split-systems/phylogenetic-tree-space/tree-space-is-cat0.md)
- [Fréchet objective has positive definite Hessian](fr-chet-objective-has-positive-definite-hessian.md)

## Remarks

The source's claims beyond the statement above. The source computes weighted Fréchet means with Sturm's stochastic algorithm and Bačák's deterministic variant (Section 2.2, Algorithm 1), and projects data onto the locus with a geometric projection algorithm adapted from Sturm's, presented without a proof of convergence and assessed by simulation against an exhaustive search (Section 4.1, Algorithms 2–3).

## Sources

- T. M. W. Nye, X. Tang, G. Weyenberg, R. Yoshida, "Principal component analysis and the locus of the Fréchet mean in the space of phylogenetic trees", Biometrika (2017), Definitions 1–2, Section 2.2 (Algorithm 1), Section 3.3, Theorem 1, Section 4.1 (Algorithms 2–3), <https://doi.org/10.1093/biomet/asx047>, PMCID PMC5793493.
