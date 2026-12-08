# Strong maxmin solutions

In a [common-value auction environment](common-value-auction-environments-with-unknown-information.md), a *strong maxmin solution* is a triple $(M, S, \beta)$ of a mechanism, an information structure and a strategy profile, with $\Pi = \Pi(M, S, \beta)$, such that

1. for every mechanism $M'$ and every equilibrium $\beta'$ of $(M', S)$, $\Pi \ge \Pi(M', S, \beta')$;
2. for every information structure $S'$ and every equilibrium $\beta'$ of $(M, S')$, $\Pi \le \Pi(M, S', \beta')$; and
3. $\beta$ is an equilibrium of $(M, S)$.

The number $\Pi$ is the *profit guarantee* of the solution. All equilibria of $(M, S)$ then give the same profit.

## Depends on

- [Common-value auction environments with unknown information](common-value-auction-environments-with-unknown-information.md)

## Proof depends on

None.

## Sources

- Benjamin Brooks and Songzi Du, "Optimal Auction Design with Common Values: An Informationally Robust Approach", Econometrica 89(3) (2021), 1313–1360, doi:10.3982/ECTA16297, Section 2.5, conditions C1–C3 (p. 1320).
