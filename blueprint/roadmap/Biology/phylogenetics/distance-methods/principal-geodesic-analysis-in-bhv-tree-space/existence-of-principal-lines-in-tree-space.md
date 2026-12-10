# Existence of principal lines in tree space

This page is about principal component analysis for a sample of phylogenetic trees in Billera–Holmes–Vogtmann tree space. It asks whether, among all tree-space lines through a base tree, some line optimizes the spread of the projected sample along the line, or the squared distances of the sample from the line.

**Setting.** Let $\mathcal T_O$ be the Billera–Holmes–Vogtmann (BHV) space of unrooted metric phylogenetic trees on a fixed taxon set $O$: each fully resolved topology $t$ contributes a nonnegative orthant $Q_t$ whose coordinates are the internal branch lengths, orthants are glued along faces where branch lengths vanish, pendant branch lengths contribute a common Euclidean factor, and $d$ is the induced geodesic (path-length) metric. $\mathcal T_O$ is a complete CAT(0) space, so any two trees are joined by a unique geodesic.

A path $\Gamma \subset \mathcal T_O$ is a *$\mathcal T_O$-line* if every sub-path of $\Gamma$ is the geodesic between its endpoints and $\Gamma$ extends to infinity in both directions. Every geodesic segment extends (not necessarily uniquely) to a $\mathcal T_O$-line. A line through $x_0$ is a $\mathcal T_O$-line that contains $x_0$. By [Closest-point projection onto a tree-space line](closest-point-projection-onto-a-tree-space-line.md), each tree $x$ has a unique closest point on a $\mathcal T_O$-line $L$, called the projection of $x$ onto $L$.

Let $x_0, x_1, \dots, x_n \in \mathcal T_O$, and for a line $L$ through $x_0$ let $y_i$ be the projection of $x_i$ onto $L$. Define

$$ f_\parallel(L) = \sum_{i=1}^n d(x_0, y_i)^2, \qquad f_\perp(L) = \sum_{i=1}^n d(x_i, y_i)^2 . $$

**Proposition.** Then some $\mathcal T_O$-line through $x_0$ maximizes $f_\parallel$, and some $\mathcal T_O$-line through $x_0$ minimizes $f_\perp$.

## Depends on

- [Closest-point projection onto a tree-space line](closest-point-projection-onto-a-tree-space-line.md)
- [Geodesics in tree space are unique](../../splits-and-quartets/tree-spaces-and-split-systems/phylogenetic-tree-space/tree-space-geodesic-unique.md)

## Proof depends on

- [Closest-point projection onto a tree-space line](closest-point-projection-onto-a-tree-space-line.md)
- [The space of phylogenetic trees is CAT(0)](../../splits-and-quartets/tree-spaces-and-split-systems/phylogenetic-tree-space/tree-space-is-cat0.md)

## Expansion

Set $R = \max_i d(x_0, x_i)$; all projections lie within distance $R$ of $x_0$, so both objectives depend on a line only through its pair of points $(z, z')$ at distance $R$ from $x_0$, which are *antipodal* ($d(z, z') = 2R$). Antipodal pairs form a closed, hence compact, subset of $S_R \times S_R$ for the sphere $S_R$ of radius $R$ about $x_0$, so continuous objectives attain their optima there, and the optimal geodesic extends to a line.

The optimizer need not be unique: a geodesic can admit several extensions to a line, and isotropic data have many optimal directions, as in Euclidean PCA. Geodesic distances are computed with the polynomial-time Owen–Provan algorithm, and the optimal line is searched for by greedy or Monte Carlo moves through the orthant structure; maximizing $f_\parallel$ was found to recover principal directions more reliably than minimizing $f_\perp$, which unlike the Euclidean case are not equivalent objectives.

## Sources

- Tom M. W. Nye, "Principal components analysis in the space of phylogenetic trees", Annals of Statistics 39(5) (2011); arXiv:1202.5132, Section 2.1, Proposition 2.2. <https://doi.org/10.48550/arXiv.1202.5132>. Published version: The Annals of Statistics 39(5) (2011), 2716–2739, <https://doi.org/10.1214/11-aos915>; the locator refers to the arXiv version.
