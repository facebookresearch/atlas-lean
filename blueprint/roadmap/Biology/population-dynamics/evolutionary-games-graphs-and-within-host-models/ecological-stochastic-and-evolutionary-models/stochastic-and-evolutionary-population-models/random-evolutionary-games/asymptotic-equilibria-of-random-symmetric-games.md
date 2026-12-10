# Asymptotic equilibria of random symmetric games

This page concerns random two-strategy $d$-player games in which payoffs do not depend on the order of co-players. It asks how the average number of internal equilibria of the replicator dynamics grows as the group size $d$ becomes large.

**Setting.** An infinite population plays $d$-player games with two strategies at frequencies $x$ and $1-x$, under the replicator dynamics. An internal equilibrium is a rest point with $x \in (0,1)$; after the substitution $y = x/(1-x)$, internal equilibria are the positive roots of a polynomial in $y$ of degree $d-1$. In a *symmetric* game, payoffs do not depend on the order of co-players, and the polynomial is $\sum_{k=0}^{d-1}\binom{d-1}{k}\xi_ky^k$, where $\xi_k$ are i.i.d. standard Gaussian random variables. Its number of internal equilibria is $\mathcal{N}^{\mathrm{sym}}_{d,2}$. The notation $f \sim g$ means $f/g \to 1$ as $d \to \infty$.

**Theorem.** As $d \to \infty$, $\mathbb{E}(\mathcal{N}^{\mathrm{sym}}_{d,2}) \sim \sqrt{(d-1)/2}$.

## Expansion

A symmetric game gives coefficients of variance $\binom{d-1}{k}^2$, in contrast with the variance $\binom{d-1}{k}$ obtained by summing independent payoff differences over orderings in an asymmetric game. Biologically, the number of internal equilibria measures the potential for stable coexistence of strategies, i.e. behavioral or biological diversity.

## Sources

- Manh Hong Duong and The Anh Han, "Random evolutionary games and random polynomials", Proceedings of the Royal Society A: Mathematical, Physical and Engineering Sciences 481 (2025), 20240911, <https://doi.org/10.1098/rspa.2024.0911>; numbering as in arXiv:2304.13831: Section 4.
