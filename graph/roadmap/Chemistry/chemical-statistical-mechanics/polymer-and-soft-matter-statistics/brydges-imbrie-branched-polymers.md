# Brydges-Imbrie Dimensional Reduction for Branched Polymers

The generating function of continuum branched polymers in $\mathbb{R}^{D+2}$ equals, up to explicit factors of $-2\pi$, the pressure of the hard-core gas in $\mathbb{R}^D$ at negative activity; consequently branched polymers in three dimensions have entropic exponent $\theta=3/2$ and in two dimensions $\theta=1$.

Let $D\ge 0$. Hard-core gas: for a rectangle $\Lambda\subset\mathbb{R}^D$ and $z\in\mathbb{C}$,

$$
Z_{HC}^{\Lambda}(z)=\sum_{N\ge 0}\frac{z^N}{N!}\int_{\Lambda^N}\prod_{1\le i<j\le N}\mathbf{1}\{|x_i-x_j|\ge 1\}\,dx_1\cdots dx_N ,
$$

where for $D=0$ the set $\Lambda$ is a single point and $Z_{HC}(z)=1+z$. Branched polymers: for a tree $T$ on the vertex set $\{1,\dots,N\}$, embed it by positions $y_1=0,y_2,\dots,y_N\in\mathbb{R}^{D+2}$ with $|y_i-y_j|=1$ for every edge $\{i,j\}\in T$; the edge vectors $y_i-y_j$, $\{i,j\}\in T$, range over the unit sphere $S^{D+1}$ with its surface measure $d\Omega$ and determine the positions. Define

$$
W(T)=\int\prod_{\{i,j\}\in T}d\Omega(y_i-y_j)\prod_{\{i,j\}\notin T}\mathbf{1}\{|y_i-y_j|\ge 1\},\qquad W(T)=1\text{ if }N=1,
$$

and $Z_{BP}(z)=\sum_{N\ge 1}\frac{z^N}{N!}\sum_{T}W(T)$, the inner sum over all trees on $\{1,\dots,N\}$. Then:

1. For all $z$ such that the right-hand side converges absolutely,

    $$
    \lim_{\Lambda\nearrow\mathbb{R}^D}\frac{1}{|\Lambda|}\log Z_{HC}^{\Lambda}(z)=-2\pi\,Z_{BP}\!\left(-\frac{z}{2\pi}\right),
    $$

    with $Z_{BP}$ computed in dimension $D+2$ (the limit is omitted when $D=0$).

2. Writing $b_N=\frac{1}{N!}\sum_TW(T)$, one has $b_N=\frac{(2\pi)^{N-1}}{N}$ in $\mathbb{R}^2$ and $b_N=\frac{N^{N-1}(2\pi)^{N-1}}{N!}$ in $\mathbb{R}^3$.

3. Hence $b_N=z_c^{-N}N^{-\theta}\,(C+o(1))$ with $C>0$, where $z_c=1/(2\pi)$, $\theta=1$ in $\mathbb{R}^2$, and $z_c=1/(2\pi e)$, $\theta=3/2$ in $\mathbb{R}^3$.

## Context

Parisi and Sourlas predicted that branched polymers in $D+2$ dimensions are governed by the Yang-Lee edge singularity in $D$ dimensions; Brydges and Imbrie proved an exact identity behind this dimensional reduction. Branched polymers model randomly branched macromolecules and lattice animals, and the identity gives their exact entropic exponents in two and three dimensions.

## Depends on

None.

## Proof depends on

None.

## Expansion

The proof represents both sides through a supersymmetric field theory: the branched-polymer generating function is written as an integral over $\mathbb{R}^{D+2}$ with additional Grassmann variables, and a supersymmetric localization identity (an integral of a function of $|x|^2+\xi\eta$ over superspace reduces to its value at the origin, the Parisi-Sourlas mechanism) collapses two dimensions. Combinatorially, the Mayer expansion of the hard-core pressure in $D$ dimensions is matched with the tree-graph expansion of branched polymers using a forest-type interpolation formula. For item 2, $D=0$ gives $\log(1+z)$, and $D=1$ gives the Tonks-gas pressure, expressible by the tree function $\sum_N N^{N-1}t^N/N!$; item 3 follows by Stirling's formula. Prerequisites: Grassmann (Berezin) integration, the supersymmetric localization lemma, the Mayer expansion with absolute convergence for small activity, and the exact one-dimensional hard-rod pressure.

## Sources

- D. C. Brydges and J. Z. Imbrie, Branched polymers and dimensional reduction, Ann. Math. 158 (2003) 1019-1039, [doi:10.4007/annals.2003.158.1019](https://doi.org/10.4007/annals.2003.158.1019)
