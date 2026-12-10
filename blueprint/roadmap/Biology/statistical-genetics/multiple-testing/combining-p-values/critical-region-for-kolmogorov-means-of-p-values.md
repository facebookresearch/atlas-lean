# Critical region for Kolmogorov means of p-values

This page is about combining several p-values by a Kolmogorov (generalized) mean, with no assumption on how the p-values depend on each other. It answers the question of how small that mean must be before it is significant at a given level.

A *p-variable* is a random variable $P$ with $\mathbb P(P \le \epsilon) \le \epsilon$ for all $\epsilon \in (0, 1)$, where $\mathbb P$ is the probability on the underlying probability space. Its values are p-values, which may be conservative. For a continuous strictly monotonic $\phi : [0, 1] \to [-\infty, \infty]$ with inverse $\psi$ (defined on $\phi([0, 1])$), the Kolmogorov mean is $M_{\phi,K}(p_1, \dots, p_K) = \psi\bigl(\tfrac1K \sum_{k=1}^K \phi(p_k)\bigr)$ (Eq. (7)).

**Theorem.** If $\phi$ is integrable, $\int_0^1 |\phi(u)|\, du < \infty$, then for every $K \ge 2$, every $\epsilon > 0$ and all p-variables $p_1, \dots, p_K$ with arbitrary dependence,
$$\mathbb P\Bigl( M_{\phi,K}(p_1, \dots, p_K) \le \psi\Bigl( \frac1\epsilon \int_0^\epsilon \phi(u)\, du \Bigr) \Bigr) \le \epsilon. \tag{11}$$

## Depends on

- [p-value merging functions](p-value-merging-function.md)

## Proof depends on

None.

## Expansion

The bound (11) is proved with robust risk aggregation results on the smallest possible quantile of an average of identically distributed variables under arbitrary dependence. The threshold involves the average of $\phi$ over the lowest $\epsilon$-tail of the uniform law.

## Sources

- V. Vovk and R. Wang, Combining p-values via averaging, Biometrika 107 (2020). <https://doi.org/10.1093/biomet/asaa027>; numbering follows the preprint <https://arxiv.org/abs/1212.4966> (version 5), Theorem 2.
