# Precise power-mean merging functions for r ≥ 1

This page is about merging $K$ p-values by a power mean with exponent at least $1$, multiplied by a constant that depends on both the exponent and $K$. It asks which constant gives a merging function that is precise.

A *merging function* on $[0, 1]^K$ is an increasing Borel function $F : [0, 1]^K \to [0, \infty)$ such that $\mathbb P(F(U_1, \dots, U_K) \le \epsilon) \le \epsilon$ for every $\epsilon \in (0, 1)$ and all random variables $U_1, \dots, U_K$ that are uniformly distributed on $[0, 1]$, with any dependence. Here $\mathbb P$ is the probability on the underlying probability space. A merging function $F$ is *precise* if, for each $\epsilon \in (0, 1)$, the supremum of $\mathbb P(F(U_1, \dots, U_K) \le \epsilon)$ over all such $U_1, \dots, U_K$ equals $\epsilon$.

For $p = (p_1, \dots, p_K) \in [0, 1]^K$ and real $r \ne 0$, the power mean is $M_{r,K}(p) = \bigl(\tfrac1K \sum_k p_k^r\bigr)^{1/r}$ (Eq. (8)).

**Proposition.** For $r \ge 1$, $\min(r + 1, K)^{1/r} M_{r,K}$ is a precise merging function for every $K \ge 2$.

## Depends on

- [p-value merging functions](p-value-merging-function.md)
- [Precise p-value merging function](is-precise-merging-function.md)

## Proof depends on

None.

## Expansion

Precision comes from matching extremal dependence structures (Appendix A).

## Sources

- V. Vovk and R. Wang, Combining p-values via averaging, Biometrika 107 (2020). <https://doi.org/10.1093/biomet/asaa027>; numbering follows the preprint <https://arxiv.org/abs/1212.4966> (version 5), Proposition 5.
