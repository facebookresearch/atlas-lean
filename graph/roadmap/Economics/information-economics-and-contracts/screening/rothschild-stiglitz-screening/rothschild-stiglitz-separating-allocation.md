# Structure of the Rothschild–Stiglitz separating insurance allocation

In any competitive equilibrium of the Rothschild–Stiglitz insurance market, the contracts assigned to the two risk types are uniquely separating: high-risk buyers receive actuarially fair full insurance, and low-risk buyers receive the maximal zero-profit partial insurance leaving high-risk buyers indifferent.

Let $(W, d, u, p_L, p_H, \lambda)$ be a [Rothschild–Stiglitz insurance economy](rothschild-stiglitz-insurance-economy.md).

**Theorem (Rothschild–Stiglitz 1976; Wilson 1977).** If a competitive equilibrium $(A, (\alpha_L, \alpha_H))$ exists, then the assigned equilibrium contracts $(\alpha_L, \alpha_H)$ are uniquely the separating pair $(\alpha_L^*, \alpha_H^*)$ characterized by:

1. **Full fair insurance for high risks:** $\alpha_H^* = (p_H d, (1 - p_H) d)$, yielding certain wealth $W_1 = W_2 = W - p_H d$ and zero profit $\pi_H(\alpha_H^*) = 0$.
2. **Constrained partial insurance for low risks:** $\alpha_L^* = (\alpha_{L,1}^*, \alpha_{L,2}^*)$ is the unique contract with $0 < \alpha_{L,1}^* + \alpha_{L,2}^* < d$ (partial coverage) satisfying zero profit for low risks and binding high-risk incentive compatibility:

    $$
    (1 - p_L) \alpha_{L,1}^* - p_L \alpha_{L,2}^* = 0, \qquad V_H(\alpha_L^*) = V_H(\alpha_H^*).
    $$

3. Low-risk buyers strictly prefer $\alpha_L^*$ to $\alpha_H^*$ and strictly suffer an information distortion relative to their first-best fair full-insurance contract $(p_L d, (1 - p_L) d)$.

**Proof sketch.** Pooling is excluded by the [pooling impossibility theorem](non-existence-of-pooling-equilibrium-in-insurance.md), so $\alpha_L \neq \alpha_H$ and nonnegative profit forces $\pi_L(\alpha_L) \ge 0$ and $\pi_H(\alpha_H) \ge 0$. Full fair insurance $\alpha_H^*$ uniquely maximizes $V_H$ on $\{\pi_H \ge 0\}$; if $\alpha_H \neq \alpha_H^*$, a slight shift of $\alpha_H^*$ into $\{\pi_H > 0\}$ yields a contract strictly preferred by high risks that earns strictly positive profit on both types, contradicting equilibrium. Thus $\alpha_H = \alpha_H^*$, so buyer optimality gives $V_H(\alpha_L) \le V_H(\alpha_H^*)$. Among contracts with $\pi_L \ge 0$ and $V_H \le V_H(\alpha_H^*)$, $\alpha_L^*$ uniquely maximizes $V_L$; if $\alpha_L \neq \alpha_L^*$, single-crossing yields a contract near $\alpha_L^*$ with $V_L(\alpha') > V_L(\alpha_L)$, $V_H(\alpha') < V_H(\alpha_H^*)$ (so $I(\alpha') = \{L\}$), and $\pi_L(\alpha') > 0$, contradicting equilibrium.

## Depends on

- [Rothschild–Stiglitz competitive insurance screening model](rothschild-stiglitz-insurance-economy.md)

## Proof depends on

- [Non-existence of pooling equilibrium in Rothschild–Stiglitz insurance](non-existence-of-pooling-equilibrium-in-insurance.md)
- [Single-crossing of indifference curves in the Rothschild–Stiglitz model](single-crossing-of-insurance-indifference-curves.md)
- [Fair full insurance is optimal](../../../choice-and-utility/full-insurance-at-actuarially-fair-prices/expected-utility-insured-wealth-le-full.md)

## Sources

- Michael Rothschild and Joseph Stiglitz, "Equilibrium in Competitive Insurance Markets: An Essay on the Economics of Imperfect Information", *The Quarterly Journal of Economics* 90(4):629–649, 1976, [doi:10.2307/1885326](https://doi.org/10.2307/1885326), Section I.6 (pp. 635–637, Figure III).
- Charles Wilson, "A Model of Insurance Markets with Incomplete Information", *Journal of Economic Theory* 16(2):167–207, 1977, [doi:10.1016/0022-0531(77)90004-7](https://doi.org/10.1016/0022-0531%2877%2990004-7), Section 4 (pp. 174–177).
