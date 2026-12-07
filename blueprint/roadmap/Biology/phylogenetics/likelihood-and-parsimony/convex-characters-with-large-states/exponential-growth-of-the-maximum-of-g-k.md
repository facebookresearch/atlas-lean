# Exponential growth of the maximum of g_k

This page asks how fast the largest number of convex characters in which every state contains at least $k$ taxa, taken over all unrooted binary trees on $n$ taxa, grows with $n$.

**Definitions.** Let $\mathcal T$ be an unrooted binary phylogenetic tree with $n$ labelled leaves (taxa). A *character* is a partition of the taxa into states; it is *convex* if the minimal subtrees spanning the different states are vertex-disjoint (the character evolves on $\mathcal T$ with no homoplasy). For $k\ge1$ let $g_k(\mathcal T)$ be the number of convex characters in which every state contains at least $k$ taxa. Two taxa form a *cherry* if they have a common neighbour in the tree. A *caterpillar* $\mathrm{Cat}_n$ is a tree on $n$ taxa with exactly two cherries; the unique trees on 1, 2 or 3 taxa are also regarded as caterpillars. Let $\alpha$ be the positive real root of the polynomial $x^k-x^{k-1}-1$, and write $\Theta(\alpha^n)$ for a quantity bounded above and below by constant multiples of $\alpha^n$.

**Theorem.** For $k\ge2$, the maximum of $g_k$ over all trees on $n$ taxa is $g_k(\mathrm{Cat}_n)$, so the maximum is $\Theta(\alpha^n)$ with $\alpha$ the positive real root of $x^k-x^{k-1}-1$.

## Expansion

The maximum is attained by the caterpillar by [Caterpillar trees maximize g_k](caterpillar-trees-maximize-g-k.md), and the caterpillar values satisfy the linear recurrence of [Recurrence for g_k on caterpillar trees](recurrence-for-g-k-on-caterpillar-trees.md), whose characteristic polynomial is $x^k-x^{k-1}-1$. Bounds on $g_k$ control the running time of algorithms that enumerate convex characters, e.g. for maximum-parsimony distance and agreement-forest problems.

## Sources

- Steven Kelk and Ruben Meuwese, "Sharp Upper and Lower Bounds on a Restricted Class of Convex Characters", The Electronic Journal of Combinatorics 29 (2022), P1.50, <https://doi.org/10.37236/10589>; numbering as in arXiv:2107.10871: Corollary 7 (Section 3).
