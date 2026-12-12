# CES exchange market and approximate equilibrium

Use the [exchange market, demand sets and competitive equilibrium](../../../../GameTheory/cooperative-games/exchange-economies/arrow-debreu-exchange-market-and-competitive-equilibrium.md) of an Arrow–Debreu exchange market with goods $G_1, \dots, G_m$ and traders $T_1, \dots, T_n$, trader $T_i$ having endowment $w_i \in \mathbb{R}^m_{\ge 0}$ and utility $u_i$ on $\mathbb{R}^m_{\ge 0}$. At a nonzero price vector $p \ge 0$ the *excess demand* $Z(p)$ is the set of vectors $\sum_i x_i - \sum_i w_i$ with each $x_i$ in $T_i$'s demand set.

- A *market equilibrium* is a nonzero price vector $p \ge 0$ such that some $z \in Z(p)$ has $z_j \le 0$ for all $j$ and $z_j < 0$ only when $p_j = 0$: a competitive equilibrium price vector of the linked page that is not zero. For $\epsilon > 0$, $p$ is an *$\epsilon$-approximate market equilibrium* if some $z \in Z(p)$ has $z_j \le \epsilon \sum_i w_{ij}$ for all $j$; only excess demand is bounded.
- The *economy graph* has the goods as vertices and an edge from $G_k$ to $G_j$ when some trader owns a positive amount of $G_k$ and her utility is non-satiated with respect to $G_j$, that is, for every bundle $x$ some bundle that differs from $x$ only in good $j$ has higher utility; the market is *strongly connected* when this graph is.
- A *CES utility* with parameter $\rho < 1$, $\rho \ne 0$, is $u(x) = \bigl(\sum_j \alpha_j x_j^{\rho}\bigr)^{1/\rho}$ with coefficients $\alpha_j \ge 0$. Zero coefficients are allowed here; for positive coefficients the demand of a CES trader is computed in [Cobb–Douglas and CES demands](../../../../GameTheory/cooperative-games/fisher-markets-and-gross-substitutes/cobb-douglas-and-ces-demands.md).
- For a fixed rational $\rho < -1$, the search problem *$\rho$-CES-APPROX* has as input a positive integer $k$, written in unary, and a strongly connected market in which every utility is CES with parameter $\rho$, with rational endowments and coefficients written in binary; a solution is a $(1/k)$-approximate market equilibrium.

## Depends on

- [Arrow–Debreu exchange market and competitive equilibrium](../../../../GameTheory/cooperative-games/exchange-economies/arrow-debreu-exchange-market-and-competitive-equilibrium.md)

## Proof depends on

None.

## Sources

- X. Chen, D. Paparas and M. Yannakakis, "The complexity of non-monotone markets", *Journal of the ACM* 64(3), Article 20, 2017, <https://doi.org/10.1145/3064810> (a refereed conference version appeared in the Proceedings of STOC 2013): Section 2.1 (Definitions 2.1–2.7 and Theorem 2.5), Section 2.2 (Definition 2.8, equation (1), the problems CES, CES-APPROX and $\rho$-CES-APPROX, Theorems 2.13 and 2.14 and Corollary 2.15).
