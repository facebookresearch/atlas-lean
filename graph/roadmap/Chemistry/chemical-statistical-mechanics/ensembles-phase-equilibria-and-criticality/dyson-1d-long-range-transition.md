# Dyson Phase Transition for 1D Long-Range Ising Ferromagnets

A one-dimensional Ising ferromagnet with couplings decaying like $n^{-\alpha}$, $1 < \alpha < 2$, has positive spontaneous magnetization at low temperature, so slowly decaying interactions defeat the one-dimensional absence of phase transitions.

Let $1 < \alpha < 2$ and $J(n) = n^{-\alpha}$ for $n \ge 1$, so that $\sum_{n \ge 1} J(n) < \infty$ but $\sum_{n \ge 1} n J(n) = \infty$. For $L \ge 1$, $\beta \ge 0$ and the plus boundary condition, let $\mu_{L, \beta}^{+}$ be the Gibbs measure on $\{-1, +1\}^{\{-L, \dots, L\}}$ with energy

$$
H_L^{+}(\sigma) = - \sum_{\substack{i < j \\ i, j \in \{-L, \dots, L\}}} J(j - i) \, \sigma_i \sigma_j - \sum_{i \in \{-L, \dots, L\}} \sum_{j \notin \{-L, \dots, L\}} J(|j - i|) \, \sigma_i ,
$$

and let $m^\ast(\beta) = \lim_{L \to \infty} \mu_{L, \beta}^{+}(\sigma_0)$, which exists by GKS monotonicity. Then there is $\beta_0 < \infty$ such that

$$
m^\ast(\beta) > 0 \quad \text{for all } \beta > \beta_0 .
$$

Consequently, for $\beta > \beta_0$ the plus and minus states differ and the chain has at least two infinite-volume Gibbs measures.

## Context

Dyson's theorem shows that sufficiently long-range interactions, like those arising from elastic or electrostatic coupling, can stabilise order even in one dimension. Together with the van Hove-Ruelle theorem and the Frohlich-Spencer result at $\alpha = 2$, it maps out exactly which power laws allow one-dimensional phase transitions.

## Depends on

None.

## Proof depends on

None.

## Expansion

Dyson introduces a hierarchical Ising model on blocks of sizes $2^k$, in which spins in the same block of level $k$ interact with a coupling depending only on $k$, and solves its low-temperature behaviour by a recursion on block magnetizations showing long-range order when the level couplings decay slowly enough, which corresponds to $\alpha < 2$. Griffiths' second inequality shows that correlations are nondecreasing in each ferromagnetic coupling, so a chain whose couplings dominate the hierarchical ones has at least as much long-range order. Since $n^{-\alpha}$ with $1 < \alpha < 2$ dominates, up to a constant factor absorbed into $\beta$, a suitable hierarchical coupling, the chain has $\lim_{n} \langle \sigma_0 \sigma_n \rangle > 0$ at low temperature, and the plus-state magnetization is positive because its square bounds that long-range order from above. Prerequisites are the GKS inequalities, the analysis of Dyson's hierarchical model, and the comparison between free-boundary long-range order and plus-boundary magnetization.

## Sources

- [F. J. Dyson, Existence of a phase-transition in a one-dimensional Ising ferromagnet, Commun. Math. Phys. 12 (1969), 91-107](https://doi.org/10.1007/BF01645907)
