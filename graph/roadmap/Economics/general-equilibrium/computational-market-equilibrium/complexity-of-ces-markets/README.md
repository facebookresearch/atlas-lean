# Complexity of CES markets

In an Arrow–Debreu exchange market whose traders have CES utilities $(\sum_j \alpha_j x_j^{\rho})^{1/\rho}$, a price vector is an $\epsilon$-approximate equilibrium when some choice of optimal bundles has excess demand at most an $\epsilon$ fraction of the supply of every good; for a fixed rational $\rho < -1$, the search problem $\rho$-CES-APPROX asks for a $(1/k)$-approximate equilibrium of a strongly connected such market.

## Idea

CES utilities interpolate between linear utilities ($\rho \to 1$) and Leontief utilities ($\rho \to -\infty$), and the definition above isolates the approximation problem for the strongly complementary range $\rho < -1$. Chen, Paparas and Yannakakis study the computational complexity of this search problem; their main theorem, PPAD-completeness for every fixed rational $\rho < -1$, is stated below as a planned statement whose proof is still to be broken down.

## Statements

- [CES exchange market and approximate equilibrium](ces-exchange-market-and-approximate-equilibrium.md)
- [Computing an approximate CES market equilibrium is PPAD-complete](approximate-ces-equilibrium-is-ppad-complete.md)

## Background

- [Markets with separable piecewise-linear concave utilities](../markets-with-separable-piecewise-linear-concave-utilities/README.md)

## Sources

- X. Chen, D. Paparas and M. Yannakakis, "The complexity of non-monotone markets", *Journal of the ACM* 64(3), Article 20, 2017, <https://doi.org/10.1145/3064810> (a refereed conference version appeared in the Proceedings of STOC 2013): Section 2.1 (Definitions 2.1–2.7 and Theorem 2.5), Section 2.2 (Definition 2.8, equation (1), the problems CES, CES-APPROX and $\rho$-CES-APPROX, Theorems 2.13 and 2.14 and Corollary 2.15).
