# Closest-point projection onto a tree-space line

This page is about projecting a phylogenetic tree onto a line in Billera–Holmes–Vogtmann tree space. It asks whether the line has a closest point to the tree, whether that point is unique, and how far along the line from a chosen base point it can lie.

**Setting.** Let $\mathcal T_O$ be the Billera–Holmes–Vogtmann (BHV) space of unrooted metric phylogenetic trees on a fixed taxon set $O$: each fully resolved topology $t$ contributes a nonnegative orthant $Q_t$ whose coordinates are the internal branch lengths, orthants are glued along faces where branch lengths vanish, pendant branch lengths contribute a common Euclidean factor, and $d$ is the induced geodesic (path-length) metric. $\mathcal T_O$ is a complete CAT(0) space, so any two trees are joined by a unique geodesic, and locally geodesic paths are globally geodesic.

A path $\Gamma \subset \mathcal T_O$ is a *$\mathcal T_O$-line* if every sub-path of $\Gamma$ is the geodesic between its endpoints and $\Gamma$ extends to infinity in both directions. If $x_0$ is a point of a $\mathcal T_O$-line $L$, the arc-length parametrization of $L$ with $L(0) = x_0$ is the map $t \mapsto L(t)$ from the real numbers onto $L$ for which $L(t)$ is the point of $L$ at signed path-length $t$ from $x_0$, so that $d(L(s), L(t)) = |s - t|$.

**Proposition.** For every $\mathcal T_O$-line $L$ and every tree $x \in \mathcal T_O$ there is a unique point $y \in L$ minimizing $d(x, y)$ over $L$. Moreover, if $x_0 \in L$ and $L(t)$ is the arc-length parametrization with $L(0) = x_0$, then $y = L(t^*)$ for some real number $t^*$ with $|t^*| \le d(x_0, x)$.

The point $y$ is called the projection of $x$ onto $L$.

## Depends on

- [Geodesics in tree space are unique](../../splits-and-quartets/tree-spaces-and-split-systems/phylogenetic-tree-space/tree-space-geodesic-unique.md)

## Proof depends on

- [The space of phylogenetic trees is CAT(0)](../../splits-and-quartets/tree-spaces-and-split-systems/phylogenetic-tree-space/tree-space-is-cat0.md)

## Expansion

Put $r = d(x_0, x)$. The CAT(0) comparison ("skinny triangle") property applied to the triangle $x_0, x, L(t)$ with $t > r$ gives $d(x, L(r)) < d(x, L(t))$, and likewise for $L(-t)$, so a minimizer lies in the compact arc $L([-r, r])$, where the continuous function $t \mapsto d(x, L(t))$ attains its minimum. If two distinct points $y, y'$ of $L$ were both at the minimal distance $\rho$, the comparison property for the triangle $y, x, y'$ would put points of $L$ strictly between them at distance less than $\rho$, a contradiction.

## Sources

- Tom M. W. Nye, "Principal components analysis in the space of phylogenetic trees", Annals of Statistics 39(5) (2011); arXiv:1202.5132, Section 2.1, Proposition 2.1 and its proof. <https://doi.org/10.48550/arXiv.1202.5132>. Published version: The Annals of Statistics 39(5) (2011), 2716–2739, <https://doi.org/10.1214/11-aos915>; the locator refers to the arXiv version.
