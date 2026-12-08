# Minimum core revenue is monotone in bids

In [the package auction model](core-selecting-package-auctions-and-truncation-reports.md), the seller's minimum payoff over the core for reported values $\hat u$,

$$
\min_{(\pi_i)_{i \in N - 0} \ge 0} \Big( w_{\hat u}(N) - \sum_{i \in N - 0} \pi_i \Big) \quad \text{subject to} \quad \sum_{i \in S} \pi_i \ge w_{\hat u}(S) \ \text{for all } S \subseteq N,
$$

where $\pi_0$ in the constraints stands for the objective $w_{\hat u}(N) - \sum_{i \in N - 0} \pi_i$, is nondecreasing in $\hat u$.

## Proof sketch

The objective increases with $w_{\hat u}(N)$ and the feasible set shrinks as each other coalition value increases, and every coalition value is nondecreasing in the reported values.

## Depends on

- [Core-selecting package auctions and truncation reports](core-selecting-package-auctions-and-truncation-reports.md)

## Proof depends on

None.

## Sources

- Robert Day and Paul Milgrom, "Core-selecting package auctions", International Journal of Game Theory 36(3–4) (2008), 393–407, doi:10.1007/s00182-007-0100-7, Section 6, Theorem 5 and its proof (p. 404).
