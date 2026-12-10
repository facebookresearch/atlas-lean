# Precision criterion for scaled power means

This page is about the merging function made from a power mean of $K$ p-values scaled by $(r+1)^{1/r}$. It asks for which exponents $r$ this merging function is precise, that is, cannot be improved for any fixed $K$.

A *merging function* on $[0, 1]^K$ is an increasing Borel function $F : [0, 1]^K \to [0, \infty)$ such that $\mathbb P(F(U_1, \dots, U_K) \le \epsilon) \le \epsilon$ for every $\epsilon \in (0, 1)$ and all random variables $U_1, \dots, U_K$ that are uniformly distributed on $[0, 1]$, with any dependence. Here $\mathbb P$ is the probability on the underlying probability space. A merging function $F$ is *precise* if, for each $\epsilon \in (0, 1)$, the supremum of $\mathbb P(F(U_1, \dots, U_K) \le \epsilon)$ over all such $U_1, \dots, U_K$ equals $\epsilon$.

For $p = (p_1, \dots, p_K) \in [0, 1]^K$, the power mean is $M_{r,K}(p) = \bigl(\tfrac1K \sum_k p_k^r\bigr)^{1/r}$ for real $r \ne 0$. Here $M_{0,K}(p) = \bigl(\prod_k p_k\bigr)^{1/K}$ is the geometric mean (Eq. (8)), and $(r+1)^{1/r}$ means $e$ at $r = 0$.

**Proposition.** For $r \in (-1, \infty)$ and $K \ge 2$, $(r + 1)^{1/r} M_{r,K}$ is precise if and only if $r \in [\tfrac{1}{K-1}, K - 1]$. In particular $2 M_{1,K}$ is precise for all $K \ge 2$.

## Depends on

- [p-value merging functions](p-value-merging-function.md)
- [Precise p-value merging function](is-precise-merging-function.md)

## Proof depends on

- [Merging by power means is asymptotically precise](merging-by-power-means-is-asymptotically-precise.md)

## Expansion

Precision comes from matching extremal dependence structures (Appendix A).

## Sources

- V. Vovk and R. Wang, Combining p-values via averaging, Biometrika 107 (2020). <https://doi.org/10.1093/biomet/asaa027>; numbering follows the preprint <https://arxiv.org/abs/1212.4966> (version 5), Proposition 4.
