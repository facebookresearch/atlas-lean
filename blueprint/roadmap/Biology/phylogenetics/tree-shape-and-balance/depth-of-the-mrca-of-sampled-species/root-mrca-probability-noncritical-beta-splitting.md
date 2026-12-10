# Root MRCA probability: noncritical beta-splitting

This page gives the exact probability that the most recent common ancestor of $k$ leaves sampled at random from a tree of Aldous's $\beta$-splitting model is the root of the tree. It covers every parameter value except the critical value $\beta = -1$.

**Setting.** In Aldous's $\beta$-splitting model ($\beta > -2$) a rooted binary tree with $n$ labeled leaves is built recursively: a clade of $m$ leaves splits into subclades of sizes $i$ and $m - i$ with probability $\pi_{m,i} = \frac{1}{c_m(\beta)}\frac{\Gamma(i + \beta + 1)\Gamma(m - i + \beta + 1)}{i!\,(m-i)!}$, $1 \le i \le m-1$. Here $\Gamma$ is the gamma function, and $c_m(\beta)$ normalizes, so that $\sum_{i=1}^{m-1}\pi_{m,i} = 1$. The value $\beta = 0$ is the Yule–Harding model, and $\beta = -3/2$ is the uniform (PDA) model. Sample $k$ of the $n$ leaves uniformly without replacement and let $D_{n,k}$ be the number of edges between the root and the most recent common ancestor (MRCA) of the sample. For real $x$ and an integer $j \ge 0$, $\binom{x}{j} = x(x-1)\cdots(x-j+1)/j!$. Also, $(\beta+1)\cdots(\beta+k)$ is the product of the $k$ factors $\beta + i$, $1 \le i \le k$.

**Theorem.** For $2 \le k \le n$, if $\beta \ne -1$:

$$\mathbb{P}(D_{n,k} = 0) = 1 - \frac{2(\beta+1)\cdots(\beta+k)}{k!\binom nk}\cdot\frac{\binom{n+2\beta+1}{n-k} - \binom{n+\beta}{n-k}}{\binom{n+2\beta+1}{n} - 2\binom{n+\beta}{n}}.$$

## Expansion

The MRCA is strictly below the root iff all $k$ sampled leaves fall in the same root subclade. So $\mathbb{P}(D_{n,k} \ge 1) = \sum_i p_n(i)\big[\binom ik + \binom{n-i}{k}\big]/\binom nk$ over the root split law $p_n$ (here $p_n(i) = \pi_{n,i}$), which sums in closed form.

## Sources

- M. Fuchs and M. Steel, "Predicting the depth of the most recent common ancestor of a random sample of $k$ species: the impact of phylogenetic tree shape", *Journal of Mathematical Biology* 92(2) (2026), 24, Theorem 1(ii) and Corollary 6, <https://doi.org/10.1007/s00285-025-02337-3> (preprint arXiv:2501.09270).
- D. Aldous, "Probability distributions on cladograms", in Random Discrete Structures, IMA Volumes in Mathematics and its Applications 76 (1996).
