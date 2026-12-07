# Geometric limit of MRCA depth for beta above -1

This page looks at the depth of the most recent common ancestor of a fixed number $k$ of leaves, sampled at random from a large tree of Aldous's $\beta$-splitting model with $\beta > -1$. It asks which limit law this depth has as the number of leaves grows.

**Setting.** In Aldous's $\beta$-splitting model ($\beta > -2$) a rooted binary tree with $n$ labeled leaves is built recursively: a clade of $m$ leaves splits into subclades of sizes $i$ and $m - i$ with probability $\pi_{m,i} = \frac{1}{c_m(\beta)}\frac{\Gamma(i + \beta + 1)\Gamma(m - i + \beta + 1)}{i!\,(m-i)!}$, $1 \le i \le m-1$. Here $\Gamma$ is the gamma function, and $c_m(\beta)$ normalizes, so that $\sum_{i=1}^{m-1}\pi_{m,i} = 1$. The value $\beta = 0$ is the Yule–Harding model. Sample $k$ of the $n$ leaves uniformly without replacement and let $D_{n,k}$ be the number of edges between the root and the most recent common ancestor (MRCA) of the sample.

**Theorem.** For fixed $k \ge 2$, as $n \to \infty$: for $\beta > -1$, $D_{n,k}$ converges in distribution to a geometric variable, $\mathbb{P}(G_k = r) = (1-q)q^r$, $r \ge 0$, with

$$q = q(\beta,k) = \frac{(\beta+2)\cdots(\beta+k)}{(2\beta+3)\cdots(2\beta+k+1)} = \frac{2\Gamma(2\beta+2)\Gamma(\beta+k+1)}{\Gamma(\beta+1)\Gamma(2\beta+k+2)}.$$

## Expansion

Iterating the root split gives a recursion for the full law of $D_{n,k}$. For $\beta > -1$, the root split fraction converges to a Beta$(\beta+1,\beta+1)$ variable. Each step down has asymptotically the same chance $q(\beta,k) = 2\,\mathbb{E}[U^k]$, $U \sim$ Beta$(\beta+1,\beta+1)$, to keep all $k$ leaves together, and this gives a geometric limit.

## Sources

- M. Fuchs and M. Steel, "Predicting the depth of the most recent common ancestor of a random sample of $k$ species: the impact of phylogenetic tree shape", *Journal of Mathematical Biology* 92(2) (2026), 24, Theorem 2(i) and Proposition 14, <https://doi.org/10.1007/s00285-025-02337-3> (preprint arXiv:2501.09270).
- D. Aldous, "Probability distributions on cladograms", in Random Discrete Structures, IMA Volumes in Mathematics and its Applications 76 (1996).
