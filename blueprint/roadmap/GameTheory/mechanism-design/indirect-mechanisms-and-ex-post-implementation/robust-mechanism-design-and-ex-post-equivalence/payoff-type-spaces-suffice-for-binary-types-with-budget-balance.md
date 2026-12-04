# Payoff type spaces suffice for binary types with budget balance

In a [quasilinear environment with budget balance](quasilinear-environments-with-budget-balance.md) with more than two agents, if every agent has at most two payoff types and $F$ is [interim implementable](interim-and-ex-post-implementability.md) on every payoff type space, then $F$ is ex post implementable.

## Proof sketch

If some agent has a single type, he absorbs any budget imbalance. Otherwise, if ex post implementation fails, Farkas' lemma gives a solution of the dual flow and weighting conditions, which with binary types can be taken with multipliers $0$ or $1$ and budget multipliers $\pm 1$, two-coloring the profiles into sources and sinks. The common prior uniform on the sources yields a payoff type space on which summing the interim constraints over all agents cancels the transfers and leaves the positive weighted sum of gains from misreporting, a contradiction.

## Depends on

- [Quasilinear environments with budget balance](quasilinear-environments-with-budget-balance.md)
- [Interim and ex post implementability](interim-and-ex-post-implementability.md)

## Proof depends on

None.

## Sources

- Dirk Bergemann and Stephen Morris, "Robust Mechanism Design", Econometrica 73(6) (2005), 1771–1813, doi:10.1111/j.1468-0262.2005.00638.x, Section 5, equations (35)–(38), Proposition 6 and its proof (pp. 1804–1808).
