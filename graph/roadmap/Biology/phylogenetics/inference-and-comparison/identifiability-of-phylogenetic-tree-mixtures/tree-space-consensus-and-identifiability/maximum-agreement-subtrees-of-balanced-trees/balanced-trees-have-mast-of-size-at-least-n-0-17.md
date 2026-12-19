# Balanced trees have MAST of size at least n^0.17

This page asks how large a maximum agreement subtree two balanced rooted binary phylogenetic trees on the same $n$ leaves must have, measured as a power of $n$.

**Setting.** A *rooted phylogenetic $X$-tree* is a rooted tree with leaf set $X$ and no degree-two vertices except the root (when $|X|=1$ it may be the single vertex of $X$). It is *binary* if $|X|=1$ or the root has degree two and every other interior vertex has degree three. Its *height* is the number of edges on a longest path from the root to a leaf. A rooted binary phylogenetic $X$-tree is *balanced* if $|X|=2^m$ and its height is $m$ (a complete binary tree with labelled leaves). For trees $\mathcal S,\mathcal T$ on the same leaf set and $Y\subseteq X$, $\mathcal S|Y$ is an *agreement subtree* if the restrictions $\mathcal S|Y$ and $\mathcal T|Y$ (minimal subtrees on $Y$ with degree-two vertices suppressed) are isomorphic as leaf-labelled trees; $\mathrm{mast}(\mathcal S,\mathcal T)$ is the largest such $|Y|$.

**Theorem.** For any two balanced rooted binary phylogenetic $X$-trees with $n=|X|$, call them $\mathcal S$ and $\mathcal T$,

$$\mathrm{mast}(\mathcal S,\mathcal T)\ge n^{0.17};$$

in particular, if $n\ge 2$, then $\mathrm{mast}(\mathcal S,\mathcal T)\ge n^{0.17}>n^{1/6}$.

## Expansion

The lower bound comes from choosing, at each level, the better of following a common subtree or combining agreement subtrees from the two halves, which yields a recursion with solution $n^{0.17}$. The source states the chain $\mathrm{mast}\ge n^{0.17}>n^{1/6}$ without the hypothesis $n\ge2$. When $n=1$ (the single-leaf tree, which is balanced of height $0$), $n^{0.17}=n^{1/6}=1$, so the strict comparison fails there, but the bound $\mathrm{mast}\ge n^{0.17}$ still holds because $\mathrm{mast}=1$.

## Sources

- Magnus Bordewich, Simone Linz, Megan Owen, Katherine St. John, Charles Semple and Kristina Wicke, "On the maximum agreement subtree conjecture for balanced trees", arXiv:2005.07357 (2020), Section 1, Theorem 1.3 (restated and proved in Section 5), <https://doi.org/10.48550/arXiv.2005.07357>.
