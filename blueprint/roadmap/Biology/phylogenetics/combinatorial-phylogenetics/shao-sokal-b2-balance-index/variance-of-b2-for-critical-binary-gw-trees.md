# Variance of B2 for critical binary GW trees

This page concerns the Shao–Sokal $B_2$ balance index of the critical binary Galton–Watson (GW) tree, in which each individual has either no child or two children. It asks for the exact variance of the index of the tree cut off after $k$ generations, and of the whole tree.

For a finite rooted phylogeny $N$ with leaf set $L$, let $p_\ell$ be the probability that the simple forward random walk from the root (choosing each outgoing edge uniformly) ends at leaf $\ell$. The Shao–Sokal **$B_2$ index** is the Shannon entropy

$$B_2(N)=-\sum_{\ell\in L}p_\ell\log_2p_\ell .$$

In a Galton–Watson tree $T$, generation $0$ is the root and each individual has a random number of children with the law of $Y$, independently of all other individuals. The critical binary Galton–Watson tree has $\mathbb P(Y=0)=\mathbb P(Y=2)=\tfrac12$. For $k\ge0$, $T_{\le k}$ is the tree truncated at generation $k$, that is, the restriction of $T$ to generations $0,\dots,k$. For the whole tree, $B_2(T)=\lim_{k\to\infty}B_2(T_{\le k})$. $\operatorname{Var}$ denotes the variance.

**Proposition.** For the critical binary Galton–Watson tree $T$ ($\mathbb P(Y=0)=\mathbb P(Y=2)=\tfrac12$) and every $k\ge0$, $\operatorname{Var}B_2(T_{\le k})=\tfrac43-2^{-k+2}+4^{-k}(k+\tfrac83)$, so $\operatorname{Var}B_2(T)=4/3$.

## Sources

- François Bienvenu, Gabriel Cardona, Celine Scornavacca, "Revisiting Shao and Sokal's $B_2$ index of phylogenetic balance", arXiv:2010.08079 (2020), Proposition 3.3 (Galton–Watson trees), numbering of v2, <https://doi.org/10.48550/arXiv.2010.08079>.
