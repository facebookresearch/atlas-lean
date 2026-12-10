# Fully k-loaded trees minimize g_k

This page asks which unrooted binary trees on $n$ taxa have the fewest convex characters in which every state contains at least $k$ taxa, and what that smallest count is as a function of $n$ and $k$.

**Definitions.** Let $\mathcal T$ be an unrooted binary phylogenetic tree with $n$ labelled leaves (taxa). A *character* is a partition of the taxa into states; it is *convex* if the minimal subtrees spanning the different states are vertex-disjoint (the character evolves on $\mathcal T$ with no homoplasy). For $k\ge1$ let $g_k(\mathcal T)$ be the number of convex characters in which every state contains at least $k$ taxa, and let $\min_{\mathcal T}g_k(\mathcal T)$ be its minimum over all trees on $n$ taxa. It is known that $g_2(\mathcal T)$ does not depend on the topology: it is the $(n-1)$-th Fibonacci number. For $k\ge2$, a tree is *fully $k$-loaded* if it is obtained from a scaffold tree on $\lceil n/(k-1)\rceil$ taxa by replacing each leaf by a subtree on $k-1$ taxa, except possibly one leaf replaced by a subtree on $n\bmod(k-1)$ taxa. Here $\phi=\tfrac{1+\sqrt5}2$ is the golden ratio.

**Theorem.** For $n\ge k\ge2$, every fully $k$-loaded tree minimizes $g_k$, and $\min_{\mathcal T}g_k(\mathcal T)=\Big\lfloor\frac{\phi^{\lceil n/(k-1)\rceil-1}}{\sqrt5}+\frac12\Big\rfloor$, the $(\lceil n/(k-1)\rceil-1)$-th Fibonacci number, which grows as $\Theta(\phi^{n/(k-1)})$.

## Expansion

In a fully $k$-loaded tree every peripheral cluster of $k-1$ taxa is too small to be a state on its own, so each must be absorbed into a larger state; the count reduces to $g_2$ of the scaffold tree, a Fibonacci number by topological neutrality of $g_2$.

## Sources

- Steven Kelk and Ruben Meuwese, "Sharp Upper and Lower Bounds on a Restricted Class of Convex Characters", The Electronic Journal of Combinatorics 29 (2022), P1.50, <https://doi.org/10.37236/10589>; numbering as in arXiv:2107.10871: Theorem 14 and Corollary 15 (Section 4).
