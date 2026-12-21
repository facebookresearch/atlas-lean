# Non-existence of pooling equilibrium in Rothschild–Stiglitz insurance

In the Rothschild–Stiglitz competitive insurance economy, no competitive equilibrium can pool low-risk and high-risk buyers on the same contract: zero insurance is broken by small profitable-entry coverage, and any nonzero break-even pooling contract is broken by a single-crossing cream-skimming contract attracting only low-risk buyers.

Let $(W, d, u, p_L, p_H, \lambda)$ be a [Rothschild–Stiglitz insurance economy](rothschild-stiglitz-insurance-economy.md) with $0 < p_L < p_H < 1$ and $\lambda \in (0, 1)$.

**Theorem (Rothschild–Stiglitz 1976; Wilson 1977).** There exists no competitive equilibrium $(A, (\alpha_L, \alpha_H))$ in which both risk types are assigned the same contract $\alpha_L = \alpha_H = \alpha^P$.

**Proof sketch.** Suppose $(A, (\alpha^P, \alpha^P))$ is a competitive equilibrium. If $\alpha^P = (0, 0)$ (no insurance), strict concavity of $u$ gives $u'(W) / u'(W - d) < 1$, so $\mathrm{MRS}_H(W, W - d) < (1 - p_H) / p_H$; hence a small positive-coverage contract $\alpha'$ priced slightly worse than high-risk fair odds satisfies $V_H(\alpha') > V_H(0, 0)$ and earns strictly positive profit on every buyer type ($\pi_L(\alpha') > \pi_H(\alpha') > 0$), violating no strictly profitable entry regardless of whether low risks also strictly prefer $\alpha'$. If $\alpha^P \neq (0, 0)$, nonnegative profit and no profitable entry force zero pooled profit $(1 - \bar{p})\alpha_1^P - \bar{p}\alpha_2^P = 0$ where $\bar{p} \in (p_L, p_H)$, so $\pi_L(\alpha^P) > 0$. By [single-crossing](single-crossing-of-insurance-indifference-curves.md), $\mathrm{MRS}_L > \mathrm{MRS}_H$ at $(W - \alpha_1^P, W - d + \alpha_2^P)$, so a nearby contract $\alpha'$ with slightly lower coverage and premium satisfies $V_L(\alpha') > V_L(\alpha^P)$, $V_H(\alpha') < V_H(\alpha^P)$ (hence $I(\alpha') = \{L\}$), and $\pi_L(\alpha') > 0$, contradicting equilibrium.

## Depends on

- [Rothschild–Stiglitz competitive insurance screening model](rothschild-stiglitz-insurance-economy.md)

## Proof depends on

- [Rothschild–Stiglitz competitive insurance screening model](rothschild-stiglitz-insurance-economy.md)
- [Single-crossing of indifference curves in the Rothschild–Stiglitz model](single-crossing-of-insurance-indifference-curves.md)

## Sources

- Michael Rothschild and Joseph Stiglitz, "Equilibrium in Competitive Insurance Markets: An Essay on the Economics of Imperfect Information", *The Quarterly Journal of Economics* 90(4):629–649, 1976, [doi:10.2307/1885326](https://doi.org/10.2307/1885326), Section I.6 (pp. 634–635, Figure II).
- Charles Wilson, "A Model of Insurance Markets with Incomplete Information", *Journal of Economic Theory* 16(2):167–207, 1977, [doi:10.1016/0022-0531(77)90004-7](https://doi.org/10.1016/0022-0531%2877%2990004-7), Section 4 (pp. 174–177).
