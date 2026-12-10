# Expected B2 of a truncated Galton–Watson tree

This page concerns the Shao–Sokal $B_2$ balance index of a random tree grown by a Galton–Watson branching process whose offspring law may change from one generation to the next. It asks for the expected index of the tree cut off after a given number of generations.

For a finite rooted phylogeny $N$ with leaf set $L$, let $p_\ell$ be the probability that the simple forward random walk from the root (choosing each outgoing edge uniformly) ends at leaf $\ell$. The Shao–Sokal **$B_2$ index** is the Shannon entropy

$$B_2(N)=-\sum_{\ell\in L}p_\ell\log_2p_\ell .$$

A time-inhomogeneous Galton–Watson tree $T$ has generations indexed by $t\ge0$, generation $0$ being the root. Each individual of generation $t$ has a random number of children with the law of a nonnegative integer random variable $Y_t$ (its offspring law), independently of all other individuals. For every generation $t\ge0$, let $\alpha_t=\mathbb P(Y_t>0)$ be the probability that an individual of generation $t$ has at least one child, and let $\eta_t=\mathbb E[\log_2(Y_t)\mathbf 1_{Y_t>0}]$, where $\mathbf 1_{Y_t>0}$ equals $1$ when $Y_t>0$ and $0$ otherwise, so the term is $0$ when $Y_t=0$. In particular $\alpha_s=\mathbb P(Y_s>0)$ for each generation $s\ge0$. For $k\ge0$, $T_{\le k}$ is the tree truncated at generation $k$, that is, the restriction of $T$ to generations $0,\dots,k$. An empty product equals $1$.

**Theorem.** For a time-inhomogeneous Galton–Watson tree $T$ with offspring law $Y_t$ in generation $t$, $\alpha_t=\mathbb P(Y_t>0)$ and $\eta_t=\mathbb E[\log_2(Y_t)\mathbf 1_{Y_t>0}]$, the tree truncated at generation $k$ satisfies
$$\mathbb E[B_2(T_{\le k})]=\sum_{t=0}^{k-1}\eta_t\prod_{s=0}^{t-1}\alpha_s .$$

## Sources

- François Bienvenu, Gabriel Cardona, Celine Scornavacca, "Revisiting Shao and Sokal's $B_2$ index of phylogenetic balance", arXiv:2010.08079 (2020), Theorem 3.1 (Galton–Watson trees), numbering of v2, <https://doi.org/10.48550/arXiv.2010.08079>.
