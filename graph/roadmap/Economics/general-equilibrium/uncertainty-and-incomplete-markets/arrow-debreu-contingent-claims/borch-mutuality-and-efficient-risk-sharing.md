# Borch–Wilson efficient risk-sharing rule under complete markets

At every interior Pareto-optimal or complete-markets Arrow–Debreu allocation of a one-good expected-utility exchange economy with common beliefs, weighted marginal utilities are equalized across consumers in every state, and individual consumption depends on the state solely through aggregate endowment.

Consider the one-period [contingent-commodity exchange economy](date-event-tree-and-contingent-commodities.md) with node set $\mathcal{N} = S$ (no date-0 good) and $L = 1$ good per state, with finite state set $S$, common strictly positive state probabilities $\pi_s > 0$, and state-independent expected utilities $U_i(x_i) = \sum_{s \in S} \pi_s u_i(x_{i,s})$ where each $u_i : [0, \infty) \to \mathbb{R}$ is continuous, and twice continuously differentiable on $(0, \infty)$ with $u_i' > 0$ and $u_i'' < 0$ there. Let $\bar{\omega}_s = \sum_{i \in I} \omega_{i,s} > 0$ denote aggregate endowment in state $s$.

**Theorem (Borch 1962; Wilson 1968).** At every interior [Pareto-efficient](../../first-welfare-theorem/is-pareto-efficient.md) allocation $x^* \gg 0$ (and in particular at every interior [Arrow–Debreu contingent-claims equilibrium](arrow-debreu-contingent-claims-equilibrium.md)):

1. **Equalized weighted marginal utilities:** There exist strictly positive welfare weights $\lambda_i > 0$ ($i \in I$) such that for all consumers $i, j \in I$ and every state $s \in S$,

    $$
    \lambda_i u_i'(x_{i,s}^*) = \lambda_j u_j'(x_{j,s}^*),
    $$

    and in particular the across-state marginal-utility ratios $u_i'(x_{i,s}^*) / u_i'(x_{i,s'}^*)$ coincide for all $i, j \in I$ and $s, s' \in S$.
2. **Mutuality principle:** If two states satisfy $\bar{\omega}_s = \bar{\omega}_{s'}$, then $x_{i,s}^* = x_{i,s'}^*$ for every consumer $i \in I$.

**Proof sketch.** By the First and Second Welfare Theorems (or Negishi KKT conditions), an interior Pareto optimum maximizes $\sum_{i \in I} \lambda_i \sum_s \pi_s u_i(x_{i,s})$ for weights $\lambda_i > 0$ subject to $\sum_i x_{i,s} = \bar{\omega}_s$, giving $\lambda_i u_i'(x_{i,s}^*) = \mu_s / \pi_s$ for all $i, s$, which yields part 1 immediately. For part 2, if $\bar{\omega}_s = \bar{\omega}_{s'}$ and $\mu_s / \pi_s > \mu_{s'} / \pi_{s'}$, strict concavity of every $u_i$ implies $x_{i,s}^* < x_{i,s'}^*$ for all $i$, contradicting $\sum_i x_{i,s}^* = \bar{\omega}_s$ and $\sum_i x_{i,s'}^* = \bar{\omega}_{s'}$.

## Depends on

- [Date-event contingent-commodity exchange economy](date-event-tree-and-contingent-commodities.md)
- [Arrow–Debreu contingent-claims equilibrium](arrow-debreu-contingent-claims-equilibrium.md)
- [Pareto efficient allocation](../../first-welfare-theorem/is-pareto-efficient.md)

## Proof depends on

- [Arrow–Debreu contingent-claims equilibrium](arrow-debreu-contingent-claims-equilibrium.md)
- [Walrasian equilibrium allocations are Pareto efficient](../../first-welfare-theorem/is-pareto-efficient-of-is-walrasian-equi.md)
- [Equilibrium with transfers under the cheaper-bundle condition](../../second-welfare-theorem/is-equilibrium-with-transfers-of-cheaper.md)
- [Karush–Kuhn–Tucker conditions for inequality constraints](../../../../Analysis/convex-analysis-and-variations/optimality-conditions-duality-and-subdifferentials/karush-kuhn-tucker-inequality.md)

## Sources

- Karl Borch, "Equilibrium in a Reinsurance Market", *Econometrica* 30(3):424–444, 1962, [doi:10.2307/1909887](https://doi.org/10.2307/1909887), Section 3 (Theorem 1, pp. 427–430).
- Robert Wilson, "The Theory of Syndicates", *Econometrica* 36(1):119–132, 1968, [doi:10.2307/1909607](https://doi.org/10.2307/1909607), Section 3 (Theorem 1, pp. 122–125).
- Kenneth J. Arrow, "The Role of Securities in the Optimal Allocation of Risk-bearing", *The Review of Economic Studies* 31(2):91–96, 1964, [doi:10.2307/2296188](https://doi.org/10.2307/2296188), Section 2 (pp. 93–95).
