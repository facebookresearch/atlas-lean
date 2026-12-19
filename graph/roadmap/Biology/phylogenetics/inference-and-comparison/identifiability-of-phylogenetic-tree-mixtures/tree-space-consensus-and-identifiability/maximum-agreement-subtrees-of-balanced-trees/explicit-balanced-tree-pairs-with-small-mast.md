# Explicit balanced tree pairs with small MAST

This page describes an explicit family of pairs of balanced rooted binary phylogenetic trees on the same leaf set, one pair for each positive integer $k$, and the exact size of their maximum agreement subtrees.

**Setting.** A *rooted phylogenetic $X$-tree* is a rooted tree with leaf set $X$ and no degree-two vertices except the root (when $|X|=1$ it may be the single vertex of $X$). It is *binary* if $|X|=1$ or the root has degree two and every other interior vertex has degree three. Its *height* is the number of edges on a longest path from the root to a leaf. A rooted binary phylogenetic $X$-tree is *balanced* if $|X|=2^m$ and its height is $m$ (a complete binary tree with labelled leaves). For trees $\mathcal S,\mathcal T$ on the same leaf set and $Y\subseteq X$, $\mathcal S|Y$ is an *agreement subtree* if the restrictions $\mathcal S|Y$ and $\mathcal T|Y$ (minimal subtrees on $Y$ with degree-two vertices suppressed) are isomorphic as leaf-labelled trees; $\mathrm{mast}(\mathcal S,\mathcal T)$ is the largest such $|Y|$.

**Theorem.** Writing $\mathcal S,\mathcal T$ for the two trees, for every positive integer $k$ there are balanced trees on $|X|=2^{2^{k+1}-k-2}$ leaves with $\mathrm{mast}(\mathcal S,\mathcal T)=2^{2^k-k}$.

## Expansion

The construction is recursive: the leaves are arranged so that each top-level split of $\mathcal S$ is spread evenly across the subtrees of $\mathcal T$ and vice versa, at every scale, which forces any agreement subtree to lose a constant factor of leaves at each of about $\log\log n$ levels relative to $\sqrt n$.

## Sources

- Magnus Bordewich, Simone Linz, Megan Owen, Katherine St. John, Charles Semple and Kristina Wicke, "On the maximum agreement subtree conjecture for balanced trees", arXiv:2005.07357 (2020), Section 4, Theorem 4.6, <https://doi.org/10.48550/arXiv.2005.07357>.
