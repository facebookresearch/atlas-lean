# Computing an approximate CES market equilibrium is PPAD-complete

Fix a rational number $\rho < -1$ and consider the search problem $\rho$-CES-APPROX of the [CES exchange market](ces-exchange-market-and-approximate-equilibrium.md): given $k$ in unary and a strongly connected market whose traders all have CES utilities with parameter $\rho$, with rational data in binary, find a $(1/k)$-approximate market equilibrium.

**Theorem.** $\rho$-CES-APPROX is PPAD-complete, PPAD being the class of total search problems that reduce in polynomial time to END-OF-THE-LINE, the search problem of finding, in the [END-OF-THE-LINE graph](../../../../TheoryOfComputation/completeness-other-classes/ppad-and-the-end-of-the-line-problem/adj.md) of maps $S, P$ given by circuits on $\{0,1\}^n$ with $P(0^n) = 0^n \ne S(0^n)$, a sink or a source other than $0^n$.

## Depends on

- [CES exchange market and approximate equilibrium](ces-exchange-market-and-approximate-equilibrium.md)
- [The END-OF-THE-LINE graph](../../../../TheoryOfComputation/completeness-other-classes/ppad-and-the-end-of-the-line-problem/adj.md)

## Proof sketch

Membership comes from the source's more general result that finding a $2^{-k}$-approximate equilibrium of a strongly connected market with CES utilities of arbitrary rational parameters $\rho_i < 1$, given in unary, is in PPAD. Hardness is proved first for markets combining linear utilities with a non-monotone family of utilities, one for which some market has an excess demand that increases with the price of the good; the reduction is from approximate equilibria of polymatrix games with two strategies per player, and the source adapts it to markets in which every utility is CES with the fixed parameter $\rho < -1$. The END-OF-THE-LINE problem and its totality are on [PPAD and the END-OF-THE-LINE problem](../../../../TheoryOfComputation/completeness-other-classes/ppad-and-the-end-of-the-line-problem/README.md). A proof page needs a definition page for the class PPAD of total search problems reducible to END-OF-THE-LINE, with its polynomial-time reductions, a page for the PPAD-completeness of approximate equilibria of polymatrix games with two strategies per player, and the existence of approximate equilibria that makes the search problem total.

## Sources

- X. Chen, D. Paparas and M. Yannakakis, "The complexity of non-monotone markets", *Journal of the ACM* 64(3), Article 20, 2017, <https://doi.org/10.1145/3064810> (a refereed conference version appeared in the Proceedings of STOC 2013): Section 2.1 (Definitions 2.1–2.7 and Theorem 2.5), Section 2.2 (Definition 2.8, equation (1), the problems CES, CES-APPROX and $\rho$-CES-APPROX, Theorems 2.13 and 2.14 and Corollary 2.15).
