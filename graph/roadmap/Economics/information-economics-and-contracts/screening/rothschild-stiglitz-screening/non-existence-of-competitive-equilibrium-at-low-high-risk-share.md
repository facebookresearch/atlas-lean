# Non-existence of Rothschild–Stiglitz equilibrium when high-risk share is low

When the population share $\lambda$ of high-risk buyers is sufficiently small, the unique candidate separating pair $\{\alpha_H^*, \alpha_L^*\}$ is broken by a profitable pooling contract, so no Rothschild–Stiglitz competitive equilibrium exists.

Let $(W, d, u, p_L, p_H)$ be fixed in a [Rothschild–Stiglitz insurance economy](rothschild-stiglitz-insurance-economy.md) and vary the high-risk share $\lambda \in (0, 1)$. Notice that the candidate [separating allocation](rothschild-stiglitz-separating-allocation.md) $(\alpha_L^*, \alpha_H^*)$ does not depend on $\lambda$.

**Theorem (Rothschild–Stiglitz 1976, Section I.6; Wilson 1977).** Whenever $\lambda \in (0, 1)$ is sufficiently small, there exists a pooling contract $\alpha^P$ satisfying $V_L(\alpha^P) > V_L(\alpha_L^*)$, $V_H(\alpha^P) > V_H(\alpha_H^*)$, and strictly positive pooled profit $(1 - \bar{p})\alpha_1^P - \bar{p}\alpha_2^P > 0$; consequently, **no** Rothschild–Stiglitz competitive equilibrium exists. Conversely, whenever a competitive equilibrium exists, the assigned contracts are $(\alpha_L^*, \alpha_H^*)$.

**Proof sketch.** Because $\alpha_L^*$ provides strictly partial insurance on the low-risk zero-profit line $(1 - p_L)\alpha_1 = p_L\alpha_2$, the low-risk full-insurance contract $(p_L d, (1 - p_L) d)$ strictly dominates both $\alpha_L^*$ for low risks and $\alpha_H^*$ for high risks. As $\lambda \downarrow 0$, the pooled zero-profit line $(1 - \bar{p})\alpha_1 = \bar{p}\alpha_2$ converges to the low-risk zero-profit line, so by continuity of $V_L$ and $V_H$ there exists for all sufficiently small $\lambda > 0$ a pooling contract $\alpha^P$ lying strictly on the profitable side of the pooled zero-profit line that strictly improves both types over $(\alpha_L^*, \alpha_H^*)$ (so $I(\alpha^P) = \{L, H\}$ and $\bar{\pi}(\alpha^P) > 0$). This breaks any equilibrium assigning $(\alpha_L^*, \alpha_H^*)$, while no pooling equilibrium can exist by the [pooling impossibility theorem](non-existence-of-pooling-equilibrium-in-insurance.md).

## Depends on

- [Rothschild–Stiglitz competitive insurance screening model](rothschild-stiglitz-insurance-economy.md)
- [Structure of the Rothschild–Stiglitz separating insurance allocation](rothschild-stiglitz-separating-allocation.md)

## Proof depends on

- [Structure of the Rothschild–Stiglitz separating insurance allocation](rothschild-stiglitz-separating-allocation.md)
- [Non-existence of pooling equilibrium in Rothschild–Stiglitz insurance](non-existence-of-pooling-equilibrium-in-insurance.md)

## Sources

- Michael Rothschild and Joseph Stiglitz, "Equilibrium in Competitive Insurance Markets: An Essay on the Economics of Imperfect Information", *The Quarterly Journal of Economics* 90(4):629–649, 1976, [doi:10.2307/1885326](https://doi.org/10.2307/1885326), Section I.6 (pp. 636–637, breaking contract $\gamma$ in Figure III).
- Charles Wilson, "A Model of Insurance Markets with Incomplete Information", *Journal of Economic Theory* 16(2):167–207, 1977, [doi:10.1016/0022-0531(77)90004-7](https://doi.org/10.1016/0022-0531%2877%2990004-7), Section 4 (pp. 174–177).
