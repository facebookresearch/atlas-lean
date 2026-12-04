# Every efficient mechanism gives each agent its marginal contribution

Under [diverse preferences](efficient-exit-and-diverse-preferences.md), if a [dynamic direct mechanism](dynamic-direct-mechanisms-and-marginal-contributions.md) is ex post incentive compatible and individually rational and satisfies efficient exit, then $V_i(\theta_0) = M_i(\theta_0)$ for every agent $i$ and initial state $\theta_0$.

## Proof sketch

If some agent got more than its marginal contribution, some transfer would lie below the pivot transfer, and a type $\theta_i^{ax}$ with $x$ between them would gain by misreporting. If it got less by some $\varepsilon$, reporting the [short-lived type](short-lived-types-pay-dynamic-pivot-transfers.md) that induces the efficient current allocation at the pivot price yields the flow marginal contribution, so the shortfall grows by the factor $1/\delta$ each period and eventually violates participation, since marginal contributions are bounded.

## Depends on

- [Efficient exit and diverse preferences](efficient-exit-and-diverse-preferences.md)
- [Dynamic direct mechanisms and marginal contributions](dynamic-direct-mechanisms-and-marginal-contributions.md)

## Proof depends on

- [Short-lived types pay dynamic pivot transfers](short-lived-types-pay-dynamic-pivot-transfers.md)

## Sources

- Dirk Bergemann and Juuso Välimäki, "The Dynamic Pivot Mechanism", Econometrica 78(2) (2010), 771–789, doi:10.3982/ECTA7260, Section 4, Lemma 2 and its proof (pp. 783–784).
