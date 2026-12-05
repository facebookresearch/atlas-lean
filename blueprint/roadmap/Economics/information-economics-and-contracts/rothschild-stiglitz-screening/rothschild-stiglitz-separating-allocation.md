# Structure of the Rothschild–Stiglitz separating insurance allocation

In any competitive equilibrium of the Rothschild–Stiglitz insurance market, the contracts purchased by the two risk types are uniquely separating: high-risk buyers receive actuarially fair full insurance, and low-risk buyers receive the maximal zero-profit partial insurance leaving high-risk buyers indifferent.

Let $(W, d, u, p_L, p_H, \lambda)$ be a [Rothschild–Stiglitz insurance economy](rothschild-stiglitz-insurance-economy.md).

**Theorem (Rothschild–Stiglitz 1976).** If a competitive equilibrium exists, then the equilibrium contracts purchased by types $H$ and $L$ are uniquely the separating pair $\{\alpha_H^*, \alpha_L^*\}$ characterized by:

1. **Full fair insurance for high risks:** $\alpha_H^* = (p_H d, (1 - p_H) d)$, yielding certain wealth $W_1 = W_2 = W - p_H d$ and zero profit $\pi_H(\alpha_H^*) = 0$.
2. **Constrained partial insurance for low risks:** $\alpha_L^* = (\alpha_{L,1}^*, \alpha_{L,2}^*)$ is the unique contract with $0 < \alpha_{L,1}^* + \alpha_{L,2}^* < d$ (partial coverage) satisfying zero profit for low risks and binding high-risk incentive compatibility:

    $$
    (1 - p_L) \alpha_{L,1}^* - p_L \alpha_{L,2}^* = 0, \qquad V_H(\alpha_L^*) = V_H(\alpha_H^*).
    $$

3. Low-risk buyers strictly prefer $\alpha_L^*$ to $\alpha_H^*$ and strictly suffer an information distortion relative to their first-best fair full-insurance contract $(p_L d, (1 - p_L) d)$.

**Proof sketch.** Pooling is excluded by the [pooling impossibility theorem](non-existence-of-pooling-equilibrium-in-insurance.md), so equilibrium must separate types with zero profit on each purchased contract. Full fair insurance maximizes $V_H$ on the high-risk zero-profit line; any other zero-profit contract $\alpha_H \neq \alpha_H^*$ admits a profitable deviation attracting high risks. For low risks, $\alpha_L$ must lie on the low-risk zero-profit line and satisfy $V_H(\alpha_L) \le V_H(\alpha_H^*)$; competition pushes $\alpha_L$ up that line to the unique binding intersection $V_H(\alpha_L^*) = V_H(\alpha_H^*)$.

## Depends on

- [Rothschild–Stiglitz competitive insurance screening model](rothschild-stiglitz-insurance-economy.md)
- [Fair full insurance is optimal](../../choice-and-utility/full-insurance-at-actuarially-fair-prices/expected-utility-insured-wealth-le-full.md)

## Proof depends on

- [Non-existence of pooling equilibrium in Rothschild–Stiglitz insurance](non-existence-of-pooling-equilibrium-in-insurance.md)
- [Single-crossing of indifference curves in the Rothschild–Stiglitz model](single-crossing-of-insurance-indifference-curves.md)
- [Fair full insurance is optimal](../../choice-and-utility/full-insurance-at-actuarially-fair-prices/expected-utility-insured-wealth-le-full.md)

## Sources

- Michael Rothschild and Joseph Stiglitz, "Equilibrium in Competitive Insurance Markets: An Essay on the Economics of Imperfect Information", *The Quarterly Journal of Economics* 90(4):629–649, 1976, [doi:10.2307/1885326](https://doi.org/10.2307/1885326), Section I.6 (pp. 635–637, Figure III).
