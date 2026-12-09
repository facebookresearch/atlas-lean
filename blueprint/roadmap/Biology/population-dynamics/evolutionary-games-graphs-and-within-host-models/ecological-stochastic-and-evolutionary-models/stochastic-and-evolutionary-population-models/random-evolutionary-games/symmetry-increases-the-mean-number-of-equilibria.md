# Symmetry increases the mean number of equilibria

This page compares random two-strategy $d$-player games in which payoffs ignore the order of co-players with those in which payoffs depend on it. It asks which kind of game has more internal equilibria of the replicator dynamics on average.

**Setting.** An infinite population plays $d$-player games with two strategies at frequencies $x$ and $1-x$, under the replicator dynamics. An internal equilibrium is a rest point with $x \in (0,1)$; after the substitution $y = x/(1-x)$, internal equilibria are the positive roots of a polynomial in $y$ of degree $d-1$. In an *asymmetric* game, payoffs depend on the order of co-players, and the polynomial is $\sum_{k=0}^{d-1}\binom{d-1}{k}^{1/2}\xi_ky^k$. Here $\xi_k$ are i.i.d. standard Gaussian random variables. Its number of internal equilibria is $\mathcal{N}_{d,2}$, with $\mathbb{E}(\mathcal{N}_{d,2}) = \tfrac12\sqrt{d-1}$ ([Expected equilibria of random asymmetric games](expected-equilibria-of-random-asymmetric-games.md), $n=2$). In a *symmetric* game, payoffs do not depend on the order of co-players, and the polynomial is $\sum_{k=0}^{d-1}\binom{d-1}{k}\xi_ky^k$ with i.i.d. standard Gaussian $\xi_k$. Its number of internal equilibria is $\mathcal{N}^{\mathrm{sym}}_{d,2}$.

**Proposition.** By [Symmetric random polynomial positive-root bound](symmetric-random-polynomial-positive-root-bound.md), for every $d > 1$, random symmetric two-strategy $d$-player games have at least as many internal equilibria on average as asymmetric ones, that is, $\mathbb{E}(\mathcal{N}^{\mathrm{sym}}_{d,2}) \ge \mathbb{E}(\mathcal{N}_{d,2}) = \tfrac12\sqrt{d-1}$.

## Expansion

Summing independent payoff differences over the $\binom{d-1}{k}$ orderings gives coefficients of variance $\binom{d-1}{k}$; a symmetric game would instead give variance $\binom{d-1}{k}^2$. The asymmetric weights $\binom{d-1}{k}^{1/2}$ are exactly the equality case of the positive-root bound. Biologically, the number of internal equilibria measures the potential for stable coexistence of strategies, i.e. behavioral or biological diversity.

## Sources

- Manh Hong Duong and The Anh Han, "Random evolutionary games and random polynomials", Proceedings of the Royal Society A: Mathematical, Physical and Engineering Sciences 481 (2025), 20240911, <https://doi.org/10.1098/rspa.2024.0911>; numbering as in arXiv:2304.13831: Section 4.
