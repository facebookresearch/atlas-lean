# Constrained Pareto optimality of quota equilibrium

Let $E$ be a [quota production economy](quota-production-economies-and-quota-equilibrium.md). For $(x, y) \in A \times Y$ let $C(x, y) = \mathrm{proj}_k\big(\sum_\omega e(\omega) + \sum_j y(j) - \sum_\omega x(\omega)\big)$ be the total net emissions of the regulated commodities. *The only externality arises from total net emissions* if $P_\omega(x_{-\omega}, y, p) = P_\omega(x'_{-\omega}, y', p')$ for every agent whenever $C(x, y) = C(x', y')$; then each agent's global preference can be read as a relation $\succ_\omega$ on pairs (own consumption, total net emissions).

A pair $(x, y)$ *Pareto dominates* $(x', y')$ if no agent strictly prefers $(x'(\omega), C(x', y'))$ to $(x(\omega), C(x, y))$ and some agent strictly prefers $(x(\omega), C(x, y))$ to $(x'(\omega), C(x', y'))$; it *strongly Pareto dominates* it if every agent strictly prefers it. A pair is *constrained (weakly) Pareto optimal* if no quota-compliant pair with the same total net emissions (strongly) Pareto dominates it.

**Theorem.** Suppose the only externality arises from total net emissions of the regulated commodities, and $Z(m)_n = \{0\}$ for all $k < n \le \ell$ (no free disposal of unregulated commodities). Let $(\bar x, \bar y, \bar p)$ be a quota equilibrium. Then:

1. $(\bar x, \bar y)$ is constrained weakly Pareto optimal;
2. if every $P_\omega(\bar x_{-\omega}, \bar y, \bar p)$ is negatively transitive and locally nonsatiated, $(\bar x, \bar y)$ is constrained Pareto optimal.

The no-free-disposal hypothesis cannot be dropped: with free disposal of an unregulated commodity, a quota equilibrium can fail to be constrained Pareto optimal. Equilibria at different quota levels can Pareto dominate one another, so quota equilibria need not be fully Pareto optimal.

The proof sums the equilibrium budget inequalities over consumers. It compares the profits of a competing production plan with equilibrium profits through profit maximization, $\bar p \cdot \hat y(j) \le \bar p \cdot \bar y(j)$, a step the source leaves implicit.

## Depends on

- [Quota production economies and quota equilibrium](quota-production-economies-and-quota-equilibrium.md)

## Proof depends on

None.

## Sources

- R. M. Anderson and H. Duanmu, "Cap-and-trade and carbon tax meet Arrow–Debreu", *Econometrica* 93(2):357–393, 2025, <https://doi.org/10.3982/ECTA22923>; published version served by the Econometric Society: Section 3.2, Definitions 3.9–3.11, Theorem 2 (proof in Appendix A.4) and footnote 48.
