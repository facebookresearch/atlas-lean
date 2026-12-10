# Exponential limit of MRCA depth for beta = -1

This page looks at the depth of the most recent common ancestor of a fixed number $k$ of leaves, sampled at random from a large tree of Aldous's critical $\beta$-splitting model ($\beta = -1$). It asks how this depth grows with the number of leaves, and which limit law it has after scaling.

**Setting.** In Aldous's $\beta$-splitting model ($\beta > -2$) a rooted binary tree with $n$ labeled leaves is built recursively: a clade of $m$ leaves splits into subclades of sizes $i$ and $m - i$ with probability $\pi_{m,i} = \frac{1}{c_m(\beta)}\frac{\Gamma(i + \beta + 1)\Gamma(m - i + \beta + 1)}{i!\,(m-i)!}$, $1 \le i \le m-1$. Here $\Gamma$ is the gamma function, and $c_m(\beta)$ normalizes, so that $\sum_{i=1}^{m-1}\pi_{m,i} = 1$. The value $\beta = -1$ is critical. Sample $k$ of the $n$ leaves uniformly without replacement and let $D_{n,k}$ be the number of edges between the root and the most recent common ancestor (MRCA) of the sample. Write $H_m = \sum_{i=1}^m 1/i$, and let $\log$ be the natural logarithm. $\operatorname{Exp}(1)$ is the standard exponential law, with $\mathbb{P}(X > x) = e^{-x}$ for $x \ge 0$.

**Theorem.** For fixed $k \ge 2$, as $n \to \infty$: for $\beta = -1$, $H_{k-1}D_{n,k}/\log n \to \operatorname{Exp}(1)$ in distribution.

## Expansion

Iterating the root split gives a recursion for the full law of $D_{n,k}$. For $\beta = -1$ the splits are typically very unbalanced, and singularity analysis of the generating functions of factorial moments (a $\log$ singularity) gives the exponential limit.

## Sources

- M. Fuchs and M. Steel, "Predicting the depth of the most recent common ancestor of a random sample of $k$ species: the impact of phylogenetic tree shape", *Journal of Mathematical Biology* 92(2) (2026), 24, Theorem 2(ii) and Theorem 12, <https://doi.org/10.1007/s00285-025-02337-3> (preprint arXiv:2501.09270).
- D. Aldous, "Probability distributions on cladograms", in Random Discrete Structures, IMA Volumes in Mathematics and its Applications 76 (1996).
