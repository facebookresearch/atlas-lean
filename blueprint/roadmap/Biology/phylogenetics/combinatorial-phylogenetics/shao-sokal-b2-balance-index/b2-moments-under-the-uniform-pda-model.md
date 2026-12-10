# B2 moments under the uniform PDA model

This page concerns the Shao–Sokal $B_2$ balance index of a rooted binary tree with $n$ labeled leaves chosen uniformly at random (the PDA model). It gives the exact mean of the index and the limit of its variance as $n$ grows.

For a finite rooted phylogeny $N$ with leaf set $L$, let $p_\ell$ be the probability that the simple forward random walk from the root (choosing each outgoing edge uniformly) ends at leaf $\ell$. The Shao–Sokal **$B_2$ index** is the Shannon entropy

$$B_2(N)=-\sum_{\ell\in L}p_\ell\log_2p_\ell .$$

For a rooted binary tree with leaf depths $\delta_\ell$ (the number of edges on the path from the root to $\ell$), $p_\ell=2^{-\delta_\ell}$.

The uniform / PDA model draws $T_n$ uniformly from the set of rooted binary trees with $n$ labeled leaves. As a Markov branching model, it splits the root into subtrees with $K_n$ and $n-K_n$ leaves, where $K_n$ has the law $q_n(k)=\frac12\binom nk\frac{t_kt_{n-k}}{t_n}$ for $k\in\{1,\dots,n-1\}$. Here $\binom nk$ is the binomial coefficient and $t_n=(2n-3)!!=1\cdot3\cdots(2n-3)$ (with $t_1=1$) is the number of rooted binary trees with $n$ labeled leaves. $\mathbb E$ and $\operatorname{Var}$ denote expectation and variance under this model.

**Theorem.** If $T_n$ is a tree sampled under the uniform / PDA model on rooted binary trees with $n$ labeled leaves, then $\mathbb E[B_2(T_n)]=\dfrac{3(n-1)}{n+1}$ and $\operatorname{Var}B_2(T_n)\to4/9$ as $n\to\infty$.

## Expansion

Under the uniform (PDA) model the split law is the Catalan-type distribution $q_n$ above, which gives a rational mean.

## Sources

- François Bienvenu, Gabriel Cardona, Celine Scornavacca, "Revisiting Shao and Sokal's $B_2$ index of phylogenetic balance", arXiv:2010.08079 (2020), Theorem 3.9 (PDA model), numbering of v2, <https://doi.org/10.48550/arXiv.2010.08079>.
