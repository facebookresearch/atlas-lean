# Non-existence of pooling equilibrium in Rothschild–Stiglitz insurance

In the Rothschild–Stiglitz competitive insurance economy, no competitive equilibrium can pool low-risk and high-risk buyers on the same contract, because single-crossing guarantees a profitable cream-skimming deviation attracting only low-risk buyers.

Let $(W, d, u, p_L, p_H, \lambda)$ be a [Rothschild–Stiglitz insurance economy](rothschild-stiglitz-insurance-economy.md) with $0 < p_L < p_H < 1$ and $\lambda \in (0, 1)$.

**Theorem (Rothschild–Stiglitz 1976).** There exists no competitive equilibrium in which both risk types purchase the same contract $\alpha^P$.

**Proof sketch.** Suppose $\alpha^P$ is purchased by both types in equilibrium. If $\alpha^P = (0, 0)$ (no insurance), strict concavity of $u$ gives $u'(W) / u'(W - d) < 1$, so $\mathrm{MRS}_H(W, W - d) < (1 - p_H) / p_H$; hence a small positive-coverage contract priced slightly worse than high-risk fair odds is strictly preferred to $(0, 0)$ by high risks (and possibly low risks) and earns strictly positive profit on every buyer type. If $\alpha^P \neq (0, 0)$, competition forces zero pooled profit $(1 - \bar{p})\alpha_1^P - \bar{p}\alpha_2^P = 0$ where $\bar{p} \in (p_L, p_H)$, so $\pi_L(\alpha^P) > 0$. By [single-crossing](single-crossing-of-insurance-indifference-curves.md), $\mathrm{MRS}_L > \mathrm{MRS}_H$ at $(W_1^P, W_2^P)$, so a nearby contract $\alpha'$ with slightly lower coverage and premium satisfies $V_L(\alpha') > V_L(\alpha^P)$, $V_H(\alpha') < V_H(\alpha^P)$, and $\pi_L(\alpha') > 0$, contradicting equilibrium.

## Depends on

- [Rothschild–Stiglitz competitive insurance screening model](rothschild-stiglitz-insurance-economy.md)

## Proof depends on

- [Rothschild–Stiglitz competitive insurance screening model](rothschild-stiglitz-insurance-economy.md)
- [Single-crossing of indifference curves in the Rothschild–Stiglitz model](single-crossing-of-insurance-indifference-curves.md)

## Sources

- Michael Rothschild and Joseph Stiglitz, "Equilibrium in Competitive Insurance Markets: An Essay on the Economics of Imperfect Information", *The Quarterly Journal of Economics* 90(4):629–649, 1976, [doi:10.2307/1885326](https://doi.org/10.2307/1885326), Section I.6 (pp. 634–635, Figure II).
