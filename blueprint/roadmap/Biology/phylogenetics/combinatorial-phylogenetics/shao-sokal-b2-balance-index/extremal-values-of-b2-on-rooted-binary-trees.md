# Extremal values of B2 on rooted binary trees

This page concerns the range of the Shao–Sokal $B_2$ balance index over all rooted binary trees with a given number $n$ of leaves. It also asks which trees attain the smallest value and which attain the largest value.

For a finite rooted phylogeny $N$ with leaf set $L$, let $p_\ell$ be the probability that the simple forward random walk from the root (choosing each outgoing edge uniformly) ends at leaf $\ell$. The Shao–Sokal **$B_2$ index** is the Shannon entropy

$$B_2(N)=-\sum_{\ell\in L}p_\ell\log_2p_\ell .$$

For a rooted binary tree with leaf depths $\delta_\ell$ (the number of edges on the path from the root to $\ell$), $p_\ell=2^{-\delta_\ell}$ and $B_2(T)=\sum_\ell\delta_\ell2^{-\delta_\ell}$. The caterpillar with $n$ leaves is the rooted binary tree with $n$ leaves in which every internal vertex has at least one child that is a leaf. The leaf depths of a tree differ by at most one when $|\delta_\ell-\delta_{\ell'}|\le1$ for every pair of leaves $\ell,\ell'$. $\lfloor x\rfloor$ is the largest integer that is at most $x$.

**Theorem.** Over all rooted binary trees $T$ with $n$ leaves, $2-2^{-n+2}\le B_2(T)\le\lfloor\log_2n\rfloor+(n-2^{\lfloor\log_2n\rfloor})/2^{\lfloor\log_2n\rfloor}$, the minimum being attained only by the caterpillar and the maximum exactly by trees whose leaf depths differ by at most one.

## Sources

- François Bienvenu, Gabriel Cardona, Celine Scornavacca, "Revisiting Shao and Sokal's $B_2$ index of phylogenetic balance", arXiv:2010.08079 (2020), Theorem 2.3 (extremal values on rooted binary trees), numbering of v2, <https://doi.org/10.48550/arXiv.2010.08079>.
