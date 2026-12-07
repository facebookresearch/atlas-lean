# Large agreement subtree among three trees

This page asks how large a rooted subtree two of any three rooted binary phylogenetic trees on the same $n$ taxa must have in common, as $n$ grows.

**Setting.** Let $T_1, T_2, T_3$ be rooted binary phylogenetic trees on the same set $X$ of $n$ taxa ($|X| = n$). A *rooted agreement subtree* of two such trees is a rooted binary phylogenetic tree on a subset $Y \subseteq X$ that is the spanning subtree over $Y$ of each of the two trees, with vertices of in-degree and out-degree one suppressed. Its size is the number $|Y|$ of its taxa.

**Proposition.** For rooted binary trees $T_1, T_2, T_3$ on the same $n$ taxa, some pair among them has a rooted agreement subtree with $\Theta(\log\log n)$ taxa.

## Expansion

Among three trees, Ramsey-type arguments guarantee a pair with a large common subtree.

## Sources

- Yufeng Wu and Louxin Zhang, "Bounding the number of reticulation events for displaying multiple trees in a phylogenetic network", Journal of Computer and System Sciences 152 (2025), 103657, <https://doi.org/10.1016/j.jcss.2025.103657>; numbering as in arXiv:2408.14202: Proposition 4.2.
