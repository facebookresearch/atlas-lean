# Best-off cell payoff in two-type versus three-type hawk–dove tumours

**Game.** Let $n \ge 2$ and $0 < v < c$. A tumour has $n$ cells. Two of them, drawn uniformly without replacement, meet to contest a resource $v$; fighting costs $c$. When the two choose their actions independently, a cell that is aggressive with probability $\alpha$ against an opponent aggressive with probability $\beta$ has expected payoff

$$u(\alpha, \beta) = \frac v2(1 - \beta) + \frac c2\Big(\frac vc - \beta\Big)\alpha,$$

([the hawk–dove payoff](../pair-payoff.md)). In a heterogeneous tumour, cells recognize the type $I$ of their opponent but not their own, so a strategy is a vector $(\alpha_I)_I$ of aggression levels toward each type, and a cell maximizes the type-averaged payoff $U = \sum_I x_I U_I$, where $x_I$ are type proportions and [$U_I$](../type-payoff.md) averages $u$ over opponents met with probabilities $(nx_J - \mathbf 1[J = I])/(n-1)$ (the [game](../game.md) of the tumour). Whenever all cells use the same strategy and both types are present, $nx_I \ge 1$ and $nx_J \ge 1$, $U_I > U_J \iff \alpha_I < \alpha_J$: the best-off type is the one receiving the least aggression ([the best-off type is the least attacked](../type-payoff-lt-type-payoff-iff.md)). This needs $v > 0$: with one cell of each type, $v = 0$ and $(\alpha_I, \alpha_J) = (0, 1)$ both payoffs are $0$. Let

$$\bar x_A = \Big(1 - \frac vc\Big)\Big(1 - \frac1n\Big), \qquad \bar x_E = \frac vc\Big(1 - \frac1n\Big).$$

([$\bar x_A$](../xbar-a.md), [$\bar x_E$](../xbar-e.md)).

For example, with $n = 10$ and $v/c = 1/2$, $\bar x_A = \bar x_E = 0.45$. The two-type formula below for $\alpha_B$ reaches $1$ at $x_A = \bar x_A$. The three-type formula reaches $1$ at $x_A = \bar x_A$ while $x_E < \bar x_E$, and $0$ at $x_E = \bar x_E$ while $x_A < \bar x_A$; at $(x_A, x_E) = (\bar x_A, \bar x_E)$ it reads $0/0$.

**Proposition.** Let $n \ge 2$ and $0 < v < c$, and let ESS mean an [evolutionarily stable strategy](../../../../../GameTheory/noncooperative-games/evolutionarily-stable-strategies-in-asymmetric-g/is-evolutionarily-stable.md).

0. (Homogeneous population) A strategy $\alpha \in [0, 1]$ is an ESS of the hawk–dove game exactly when $\alpha = v/c$.
1. (Two types, low heterogeneity) For types $A, B$ with [proportions](../two-type-proportions.md) $(x_A, 1 - x_A)$, at least one $A$-cell ($n x_A \ge 1$) and $x_A < \bar x_A$, let $\alpha_B = \tfrac{n-1}{n - nx_A - 1}\tfrac vc$ ([$\alpha_B$](../alpha-b2.md)). Then $0 < \alpha_B < 1$, and the ESSs with $U_A > U_B$ are exactly $(\alpha_A, \alpha_B) = (0, \alpha_B)$, at which $A$ earns the [best-off payoff](../best-off-payoff-two.md) $U_A^{**}(x_A)$. The function $U_A^{**}$ is strictly increasing and strictly convex on $x_A < \bar x_A$, and $\alpha_B = 1$ at $x_A = \bar x_A$.
2. (Three types, high heterogeneity) For types $A, B, E$ with [proportions](../three-type-proportions.md) $(x_A, 1 - x_A - x_E, x_E)$ and at least one cell of each type, there is an ESS with $U_A > U_B > U_E$ if and only if $x_A < \bar x_A$ and $x_E < \bar x_E$. The ESSs with $U_A > U_B > U_E$ are then exactly

    $$(\alpha_A, \alpha_B, \alpha_E) = \Big(0,\ \frac{(n-1)v/c - nx_E}{n - nx_A - nx_E - 1},\ 1\Big)$$

    ([$\alpha_B$](../alpha-b3.md)), at each of which $A$ earns the [best-off payoff](../best-off-payoff-three.md) $U_A^{***}(x_A, x_E)$. For $x_E < \bar x_E$ it is strictly increasing in $x_A < \bar x_A$, and for $x_A < \bar x_A$ it is strictly decreasing in $x_E < \bar x_E$. For $x_A > \bar x_A$, the strategy $(\alpha_A, 1, 1)$ with [$\alpha_A$ of the high case](../alpha-ahigh.md) is an ESS with $U_A > U_B = U_E$, the strategy $(\alpha_A, 1)$ is an ESS of the two-type game with the same $x_A$, and the $A$-cells and $B$-cells earn the same as there.
3. (Heterogeneity penalizes the best-off clone) If $y < \bar x_A$ and $0 < x_E < \bar x_E$, then $U_A^{***}(y, x_E) < U_A^{**}(y)$: at equal proportion of the best-off type, its cells earn more in the two-type tumour than in the three-type tumour.

## Expansion

Since $u$ is affine in the cell's own strategy, with $u(0, 0) = v/2$, the type-averaged payoff [is affine too](../payoff-eq.md): $U = f(\beta) + \sum_I f_I(\beta)\alpha_I$ with $f_I(\beta) \propto \frac{nx_I}{n-1}\big(\frac vc(1 - \frac1n) - \sum_J x_J\beta_J + \frac{\beta_I}{n}\big)$, so at a symmetric equilibrium each $\alpha_I$ is $0$, $1$, or interior with $f_I = 0$. For part 2 let $A$ be untouched ($\alpha_A = 0$), $E$ fully attacked ($\alpha_E = 1$) and $B$ indifferent ($f_B = 0$). Then $(nx_B - 1)\alpha_B = (n-1)\frac vc - nx_E$ with $x_B = 1 - x_A - x_E$. An ESS must have $nx_B > 1$: with a single $B$-cell $f_B$ does not depend on the aggression toward $B$, and a strategy that changes only $\alpha_B$ does as well as the original against either of the two, as for $(0, \frac12, 1)$ when $n = 3$, $\frac vc = \frac12$ and there is one cell of each type. Dividing by $nx_B - 1$ gives the formula for $\alpha_B$, and the requirement $0 < \alpha_B < 1$ gives the two thresholds. Conversely, below both thresholds $nx_B > 1$ and $f_A < 0 = f_B < f_E$. A mutant with $\alpha_A \ne 0$ or $\alpha_E \ne 1$ does worse than the resident against the resident. One that changes only $\alpha_B$ does as well as the resident against the resident and worse than the resident against itself, since $f_B$ decreases strictly in the opponent's aggression toward $B$. In the two low-threshold equilibria compared in part 3, opponents never attack $A$. With a third, fully attacked type present, $A$ attacks less often on average, so it earns less; comparing the closed forms gives part 3. Biologically, more diverse tumours restrain their most aggressive clone, consistent with better outcomes observed for high-heterogeneity renal tumours in the motivating case series.

## Sources

- A. Laruelle, A. Rocha, C. Manini, J. I. López, E. Inarra, "Effects of heterogeneity on cancer: a game theory perspective", Bulletin of Mathematical Biology 85 (2023) 72, Eqs. (1)–(7) and Propositions 1–3 (proofs in Appendices B–F), <https://doi.org/10.1007/s11538-023-01178-9>, PMCID PMC10279587.
