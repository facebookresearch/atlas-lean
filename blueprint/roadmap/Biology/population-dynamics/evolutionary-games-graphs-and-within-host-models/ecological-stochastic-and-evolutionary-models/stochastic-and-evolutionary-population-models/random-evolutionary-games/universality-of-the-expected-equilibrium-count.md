# Universality of the expected equilibrium count

This page concerns random asymmetric $d$-player games with two strategies whose normalized payoff coefficients need not be Gaussian. It asks whether the average number of internal equilibria still has the same leading-order behaviour for large $d$.

**Setting.** An infinite population plays $d$-player games with two strategies at frequencies $x$ and $1-x$, under the replicator dynamics. The game is *asymmetric*: payoffs depend on the order of co-players. For each ordering of the $d-1$ co-players, the payoff difference is the payoff to strategy 1 minus the payoff to strategy 2 against that ordering. The aggregated coefficient $b_k$ is the sum of these payoff differences over the $\binom{d-1}{k}$ orderings in which $k$ co-players use strategy 1. An internal equilibrium is a rest point with $x \in (0,1)$; after the substitution $y = x/(1-x)$, the internal equilibria are the positive roots of $\sum_{k=0}^{d-1}b_ky^k$. Let $\mathcal{N}_{d,2}$ be the number of internal equilibria. The underlying coefficients are $\xi_k = \binom{d-1}{k}^{-1/2}b_k$, so that $b_k = \binom{d-1}{k}^{1/2}\xi_k$. $O(f)$ denotes a quantity bounded in absolute value by a constant times $f$ as $d\to\infty$.

**Theorem.** If the underlying coefficients $\xi_k$ are independent with mean $0$, variance $1$ and finite $(2+\varepsilon)$-moment for some $\varepsilon > 0$, then $\mathbb{E}(\mathcal{N}_{d,2}) = \tfrac12\sqrt{d-1} + O\big((d-1)^{1/2 - c}\big)$ for some $c = c(\varepsilon) > 0$.

## Expansion

The universality comes from Tao–Vu's result on the expected number of real roots of elliptic random polynomials.

## Sources

- Manh Hong Duong and The Anh Han, "Random evolutionary games and random polynomials", Proceedings of the Royal Society A: Mathematical, Physical and Engineering Sciences 481 (2025), 20240911, <https://doi.org/10.1098/rspa.2024.0911>; numbering as in arXiv:2304.13831: Theorem 3.4 (Section 3.4).
