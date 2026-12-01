# Instrumental quantile treatment effects

When potential outcomes are strictly increasing in a uniformly distributed rank, the ranks are independent of the instrument given covariates, and ranks are invariant or similar across treatment states given the selection unobservables, the quantile treatment response function satisfies $P[Y \le q(D, X, \tau) \mid X, Z] = \tau$ almost surely for every $\tau \in (0, 1)$.

## Idea

Conditioning on an instrument usually fails to recover causal quantities when effects are heterogeneous. Rank invariance, or its weaker form rank similarity, keeps an individual's position in the outcome distribution comparable across treatment states, so the event "the outcome is below the $\tau$-quantile of its potential outcome" has probability $\tau$ whatever treatment is selected. The result gives a causal foundation for nonlinear quantile moment conditions; it is stated here for a binary treatment, and the source extends it to discrete and continuous treatments.

## Statements

- [Main testable implication of the IVQR model](ivqr-main-testable-implication.md)
- [The instrumental quantile treatment effects model](ivqr-model.md): conditions A1–A5

## Sources

- V. Chernozhukov and C. Hansen, "An IV model of quantile treatment effects", *Econometrica* 73(1):245–261, 2005, <https://doi.org/10.1111/j.1468-0262.2005.00570.x>, Section 2.
