# B2 moments under the Yule model

This page concerns the Shao–Sokal $B_2$ balance index of a random rooted binary tree with $n$ leaves drawn from the Yule (equal-rate Markov) model. It gives the exact mean of the index and the limit of its variance as $n$ grows.

For a finite rooted phylogeny $N$ with leaf set $L$, let $p_\ell$ be the probability that the simple forward random walk from the root (choosing each outgoing edge uniformly) ends at leaf $\ell$. The Shao–Sokal **$B_2$ index** is the Shannon entropy

$$B_2(N)=-\sum_{\ell\in L}p_\ell\log_2p_\ell .$$

For a rooted binary tree with leaf depths $\delta_\ell$ (the number of edges on the path from the root to $\ell$), $p_\ell=2^{-\delta_\ell}$.

A Markov branching tree with $n$ leaves is built from root-split distributions $q_n$ on $\{1,\dots,n-1\}$: the tree with one leaf is the root alone, and for $n\ge2$ one samples the root split $K_n$ with law $q_n$ and lets the two subtrees of the root be independent Markov branching trees with $K_n$ and $n-K_n$ leaves. The Yule / equal-rate Markov model is the Markov branching model with $q_n(k)=\frac1{n-1}$ for every $k\in\{1,\dots,n-1\}$. It gives trees with the same shape as the genealogy of the Yule pure-birth process. $\mathbb E$ and $\operatorname{Var}$ denote expectation and variance under this model.

**Theorem.** If $T_n$ is a tree with $n$ leaves sampled under the Yule / equal-rate Markov model, then $\displaystyle\mathbb E[B_2(T_n)]=\sum_{k=1}^{n-1}\frac1k$ and $\operatorname{Var}B_2(T_n)\to2-\pi^2/6$ as $n\to\infty$.

## Expansion

Under the Yule model $K_n$ is uniform on $\{1,\dots,n-1\}$, and the root-split recursion for the mean solves to a harmonic number.

## Sources

- François Bienvenu, Gabriel Cardona, Celine Scornavacca, "Revisiting Shao and Sokal's $B_2$ index of phylogenetic balance", arXiv:2010.08079 (2020), Theorem 3.7 (Yule model), numbering of v2, <https://doi.org/10.48550/arXiv.2010.08079>.
