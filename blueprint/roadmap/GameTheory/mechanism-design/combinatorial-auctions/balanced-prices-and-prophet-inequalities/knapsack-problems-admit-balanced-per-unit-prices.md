# Knapsack problems admit balanced per-unit prices

For the knapsack problem in [the posted-price model](posted-price-mechanisms-for-general-feasibility-constraints.md), where agent $i$ has value $v_i$ for at least $s_i \le 1/2$ units of a unit capacity, the static anonymous per-unit price obtained from any allocation algorithm $\mathrm{ALG}$ by charging $x_i \cdot v(\mathrm{ALG}(v))$ for $x_i$ units is [$(1, 2)$-balanced](balanced-pricing-rules.md), giving a $(3 + \varepsilon)$-approximate polynomial-time posted-price mechanism. Without the restriction $s_i \le 1/2$, the better of this mechanism and a single take-it-or-leave-it price for the whole unit gives a $(5 + \varepsilon)$-approximation.

## Proof sketch

Balancedness follows by charging the welfare of the residual instance against the capacity already used. For large requests, at most one agent with $s_i > 1/2$ can win, so a single price for the whole unit is a $2$-approximation on that part, and the better of the two mechanisms is within a factor $5$.

## Depends on

- [Posted-price mechanisms for general feasibility constraints](posted-price-mechanisms-for-general-feasibility-constraints.md)
- [Balanced pricing rules](balanced-pricing-rules.md)

## Proof depends on

- [Balanced prices yield prophet inequalities](balanced-prices-yield-prophet-inequalities.md)

## Sources

- Paul Dütting, Michal Feldman, Thomas Kesselheim and Brendan Lucier, "Prophet Inequalities Made Easy: Stochastic Optimization by Pricing Nonstochastic Inputs", SIAM Journal on Computing 49(3) (2020), 540–582, doi:10.1137/20M1323850, Section 4, Theorems 1.7 and 4.2 with proofs (pp. 546, 553–554).
