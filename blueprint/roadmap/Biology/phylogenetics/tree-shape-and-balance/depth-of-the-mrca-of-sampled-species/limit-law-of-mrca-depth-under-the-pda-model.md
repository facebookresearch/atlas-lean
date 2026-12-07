# Limit law of MRCA depth under the PDA model

This page looks at the depth of the most recent common ancestor of a fixed number $k$ of leaves, sampled at random from a large uniform (PDA) tree, which is Aldous's $\beta$-splitting model with $\beta = -3/2$. It asks how this depth grows with the number of leaves, and which limit law it has after scaling.

**Setting.** In Aldous's $\beta$-splitting model ($\beta > -2$) a rooted binary tree with $n$ labeled leaves is built recursively: a clade of $m$ leaves splits into subclades of sizes $i$ and $m - i$ with probability $\pi_{m,i} = \frac{1}{c_m(\beta)}\frac{\Gamma(i + \beta + 1)\Gamma(m - i + \beta + 1)}{i!\,(m-i)!}$, $1 \le i \le m-1$. Here $\Gamma$ is the gamma function, and $c_m(\beta)$ normalizes, so that $\sum_{i=1}^{m-1}\pi_{m,i} = 1$. The value $\beta = -3/2$ is the uniform (PDA) model. Sample $k$ of the $n$ leaves uniformly without replacement and let $D_{n,k}$ be the number of edges between the root and the most recent common ancestor (MRCA) of the sample. The Catalan number is $C_{k-1} = \frac{1}{k}\binom{2k-2}{k-1}$.

**Theorem.** For fixed $k \ge 2$, as $n \to \infty$: for $\beta = -3/2$, $D_{n,k}/\sqrt{n} \to D_k$, the law determined by the moments $\mathbb{E}D_k^m = \dfrac{m!\,C_{k-1}4^{1-k}k!\sqrt{\pi}}{\Gamma(k + (m-1)/2)}$, with $C_{k-1}$ the Catalan number. The convergence is in distribution.

## Expansion

Iterating the root split gives a recursion for the full law of $D_{n,k}$. For $\beta = -3/2$ the splits are typically very unbalanced, and singularity analysis of the generating functions of factorial moments (a square-root singularity at $z = 1/4$) gives the moment-determined limit.

## Sources

- M. Fuchs and M. Steel, "Predicting the depth of the most recent common ancestor of a random sample of $k$ species: the impact of phylogenetic tree shape", *Journal of Mathematical Biology* 92(2) (2026), 24, Theorem 2(iii) and Theorem 9, <https://doi.org/10.1007/s00285-025-02337-3> (preprint arXiv:2501.09270).
- D. Aldous, "Probability distributions on cladograms", in Random Discrete Structures, IMA Volumes in Mathematics and its Applications 76 (1996).
