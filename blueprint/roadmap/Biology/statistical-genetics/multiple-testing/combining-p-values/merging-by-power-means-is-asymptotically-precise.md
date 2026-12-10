# Merging by power means is asymptotically precise

This page is about merging p-values by a power mean multiplied by a constant, for exponents above $-1$. It asks whether the scaled mean is a valid merging function for every number of p-values, and whether the constant can be made smaller when that number is large.

A *p-variable* is a random variable $P$ with $\mathbb P(P \le \epsilon) \le \epsilon$ for all $\epsilon \in (0, 1)$, where $\mathbb P$ is the probability on the underlying probability space. A *merging function* on $[0, 1]^K$ is an increasing Borel function $F : [0, 1]^K \to [0, \infty)$ such that $F(U_1, \dots, U_K)$ is a p-variable for all random variables $U_1, \dots, U_K$ that are uniformly distributed on $[0, 1]$, with any dependence. A family $F_K$, $K = 2, 3, \dots$, of merging functions on $[0, 1]^K$ is *asymptotically precise* if, for every $a \in (0, 1)$, $a F_K$ is not a merging function for large enough $K$.

For $p = (p_1, \dots, p_K) \in [0, 1]^K$, the power mean is $M_{r,K}(p) = \bigl(\tfrac1K \sum_k p_k^r\bigr)^{1/r}$ for real $r \ne 0$. Here $M_{0,K}(p) = \bigl(\prod_k p_k\bigr)^{1/K}$ is the geometric mean and $M_{\infty,K}(p) = \max(p_1, \dots, p_K)$ (Eq. (8)). The family below is indexed by $K = 2, 3, \dots$.

**Proposition.** For $r \in (-1, \infty]$, $(r + 1)^{1/r} M_{r,K}$ is a merging function for every $K$, and the family is asymptotically precise; here $(r+1)^{1/r}$ means $e$ at $r = 0$ and $1$ at $r = \infty$. So twice the arithmetic mean and $e$ times the geometric mean are valid p-values.

## Depends on

- [p-value merging functions](p-value-merging-function.md)
- [Asymptotically precise family of p-value merging functions](is-asymptotically-precise-family.md)

## Proof depends on

- [Critical region for Kolmogorov means of p-values](critical-region-for-kolmogorov-means-of-p-values.md)

## Expansion

With $\phi(u) = u^r$, $r > -1$, the threshold in the bound (11) of [Critical region for Kolmogorov means of p-values](critical-region-for-kolmogorov-means-of-p-values.md) is $\bigl(\epsilon^r/(r+1)\bigr)^{1/r} = \epsilon (r + 1)^{-1/r}$. This gives the merging property. Asymptotic precision comes from matching extremal dependence structures (Appendix A).

## Sources

- V. Vovk and R. Wang, Combining p-values via averaging, Biometrika 107 (2020). <https://doi.org/10.1093/biomet/asaa027>; numbering follows the preprint <https://arxiv.org/abs/1212.4966> (version 5), Proposition 3.
