# Exact count of one-component TC networks

This page counts one-component $d$-combining tree-child (TC) networks by their number of leaves and their number of reticulations. It answers the question of how many such networks have $n$ labeled leaves and $k$ reticulations.

**Setting.** A rooted phylogenetic network with $n$ labeled leaves is *$d$-combining* ($d \ge 2$) if every internal vertex is either a tree vertex (indegree $1$, outdegree $2$) or a reticulation (indegree $d$, outdegree $1$); $d = 2$ is the usual bicombining case. It is *tree-child* if every non-leaf vertex has a child that is not a reticulation, and *one-component* if every reticulation is immediately followed by a leaf.

**Theorem.** The number of one-component $d$-combining tree-child networks with $n$ leaves and $k$ reticulations, $0 \le k \le n-1$, is
$$\mathrm{OTC}^{(d)}_{n,k} = \binom{n}{k}\,\frac{(2n + (d-2)k - 2)!}{(d!)^k\,2^{\,n-k-1}\,(n-k-1)!}.$$

## Expansion

Combinatorially, a one-component network is a phylogenetic tree with $n-k$ leaves in which $k$ of the leaf-attaching positions are replaced by reticulations with a pendant leaf, whose $d$ incoming arcs are inserted into edges of the tree; counting the ways to choose the reticulated leaves ($\binom nk$), the underlying tree, and ordered insertions of the $dk$ reticulation arcs (divided by $d!$ for each reticulation) gives the closed form.

## Sources

- Yu-Sheng Chang, Michael Fuchs, Hexuan Liu, Michael Wallner and Guan-Ru Yu, "Enumerative and distributional results for d-combining tree-child networks", arXiv:2209.03850 (2022), Theorem 2.1 (Section 2.1), <https://doi.org/10.48550/arXiv.2209.03850>. Published version: Advances in Applied Mathematics 157 (2024) 102704, <https://doi.org/10.1016/j.aam.2024.102704>.
