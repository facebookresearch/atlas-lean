# Root MRCA probability: critical beta-splitting

This page asks how likely it is that the most recent common ancestor of $k$ leaves sampled at random from a tree of Aldous's critical $\beta$-splitting model ($\beta = -1$) is the root of the tree. It asks this exactly for each $n$, and also as the number $n$ of leaves grows.

**Setting.** In Aldous's $\beta$-splitting model ($\beta > -2$) a rooted binary tree with $n$ labeled leaves is built recursively: a clade of $m$ leaves splits into subclades of sizes $i$ and $m - i$ with probability $\pi_{m,i} = \frac{1}{c_m(\beta)}\frac{\Gamma(i + \beta + 1)\Gamma(m - i + \beta + 1)}{i!\,(m-i)!}$, $1 \le i \le m-1$. Here $\Gamma$ is the gamma function, and $c_m(\beta)$ normalizes, so that $\sum_{i=1}^{m-1}\pi_{m,i} = 1$. The value $\beta = -1$ is critical, and this page takes $\beta = -1$. Sample $k$ of the $n$ leaves uniformly without replacement and let $D_{n,k}$ be the number of edges between the root and the most recent common ancestor (MRCA) of the sample. Write $H_m = \sum_{i=1}^m 1/i$. When $k$ depends on $n$, $k \sim n^\alpha$ means $k/n^\alpha \to 1$ as $n \to \infty$.

**Theorem.** For $2 \le k \le n$, if $\beta = -1$: $\mathbb{P}(D_{n,k} = 0) = H_{k-1}/H_{n-1}$, which tends to $0$ for fixed $k$ but to $\alpha$ when $k \sim n^\alpha$, $0 < \alpha \le 1$.

## Expansion

The MRCA is strictly below the root iff all $k$ sampled leaves fall in the same root subclade. So $\mathbb{P}(D_{n,k} \ge 1) = \sum_i p_n(i)\big[\binom ik + \binom{n-i}{k}\big]/\binom nk$ over the root split law $p_n$ (here $p_n(i) = \pi_{n,i}$), which sums in closed form.

## Sources

- M. Fuchs and M. Steel, "Predicting the depth of the most recent common ancestor of a random sample of $k$ species: the impact of phylogenetic tree shape", *Journal of Mathematical Biology* 92(2) (2026), 24, Theorem 1(i) and Corollary 5, <https://doi.org/10.1007/s00285-025-02337-3> (preprint arXiv:2501.09270).
- D. Aldous, "Probability distributions on cladograms", in Random Discrete Structures, IMA Volumes in Mathematics and its Applications 76 (1996).
