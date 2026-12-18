# Multiple equilibria of time-consistent interest-rate policy

In the [interest-rate policy model](interest-rate-policy-and-welfare.md), assume $\beta - (1 - \rho_0) > 0$ and that $L$ is continuously differentiable on $[\rho_0, 1]$. The source assumes only $L'(1) = 0$ and argues the last claim below from it; continuity of $L'$ is added here to make that argument rigorous. Every $R^{nc}$ with $R^{nc} \in \mathcal R(R^{nc})$ is an equilibrium rate: investors and banks correctly anticipate that the central bank sets $R = R^{nc}$ in a crisis, banks invest at scale $i(R^{nc})$ and issue short-term debt $(\pi - 1 + \rho_0/R^{nc})\,i(R^{nc})$. Moreover, there is $\chi > 0$ such that every $R^{nc} \in [1 - \chi, 1]$ is an equilibrium rate. The commitment rate $R^{nc} = 1$ is always an equilibrium, and there are always others below it.

## Depends on

- [Interest-rate policy in the maturity-mismatch economy](interest-rate-policy-and-welfare.md)

## Proof depends on

- [Mean value theorem for real functions](../../../Analysis/real-functions/differential-calculus/rolle-s-theorem-and-the-mean-value-theorem/mean-value-theorem.md)

Fixed points are equilibria by construction. Rewriting $W^{\text{ex post}}(R^{nc}; R^{nc}) \ge W^{\text{ex post}}(R; R^{nc})$ gives condition (4) of the source; its left side is at least a positive multiple of $R - R^{nc}$ for $R^{nc}$ near $1$, while by the mean value theorem and continuity of $L'$ with $L'(1) = 0$ its right side is at most a vanishing multiple of $R - R^{nc}$.

## Sources

- E. Farhi and J. Tirole, "Collective Moral Hazard, Maturity Mismatch, and Systemic Bailouts", *American Economic Review* 102(1):60–93, 2012, [doi:10.1257/aer.102.1.60](https://doi.org/10.1257/aer.102.1.60), Section III, Assumption 7 and Proposition 2 with the argument after it (condition (4) and $L'(1) = 0$); locators refer to the authors’ manuscript of February 2011 marked as forthcoming in the journal.
