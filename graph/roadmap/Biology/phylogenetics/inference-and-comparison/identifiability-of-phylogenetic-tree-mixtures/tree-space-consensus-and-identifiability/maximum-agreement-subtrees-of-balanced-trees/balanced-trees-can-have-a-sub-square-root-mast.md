# Balanced trees can have a sub-square-root MAST

How large must a maximum agreement subtree of two balanced rooted binary phylogenetic trees on the same $n$ leaves be? This page concerns the conjecture of Martin and Thatte that such a subtree always has at least $n^{1/2}$ leaves.

**Setting.** A *rooted phylogenetic $X$-tree* is a rooted tree with leaf set $X$ and no degree-two vertices except the root (when $|X|=1$ it may be the single vertex of $X$). It is *binary* if $|X|=1$ or the root has degree two and every other interior vertex has degree three. Its *height* is the number of edges on a longest path from the root to a leaf. A rooted binary phylogenetic $X$-tree is *balanced* if $|X|=2^m$ and its height is $m$ (a complete binary tree with labelled leaves). For trees $\mathcal S,\mathcal T$ on the same leaf set and $Y\subseteq X$, $\mathcal S|Y$ is an *agreement subtree* if the restrictions $\mathcal S|Y$ and $\mathcal T|Y$ (minimal subtrees on $Y$ with degree-two vertices suppressed) are isomorphic as leaf-labelled trees; $\mathrm{mast}(\mathcal S,\mathcal T)$ is the largest such $|Y|$. Martin and Thatte conjectured that two balanced trees on $n$ leaves always satisfy $\mathrm{mast}\ge n^{1/2}$.

**Theorem.** For every $c>0$ there are balanced rooted binary phylogenetic $X$-trees $\mathcal S,\mathcal T$, $n=|X|$, with

$$\mathrm{mast}(\mathcal S,\mathcal T)<c\,n^{1/2}.$$

## Expansion

The explicit family of balanced trees on $|X|=2^{2^{k+1}-k-2}$ leaves with $\mathrm{mast}(\mathcal S,\mathcal T)=2^{2^k-k}$ gives this: since $(2^{2^{k+1}-k-2})^{1/2}=2^{2^k-k/2-1}$, the ratio $\mathrm{mast}/n^{1/2}=2^{1-k/2}\to0$. The counterexamples are atypical: for two balanced trees whose leaf labelings are chosen uniformly at random, the expected MAST size is $\Theta(n^{1/2})$, a result of Misra and Sullivant quoted in the source's Section 1.

## Sources

- Magnus Bordewich, Simone Linz, Megan Owen, Katherine St. John, Charles Semple and Kristina Wicke, "On the maximum agreement subtree conjecture for balanced trees", arXiv:2005.07357 (2020), Section 1, Theorem 1.1, <https://doi.org/10.48550/arXiv.2005.07357>.
