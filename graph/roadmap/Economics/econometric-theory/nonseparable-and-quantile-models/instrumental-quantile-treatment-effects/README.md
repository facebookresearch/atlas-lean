# Instrumental quantile treatment effects

Suppose that, given covariates, each potential outcome is strictly increasing in a uniformly distributed rank, the ranks are independent of the instrument, treatment is a function of the instrument, the covariates and unobservables $V$, the ranks are invariant or similar across treatment states given $V$, and the observed outcome is the potential outcome of the treatment taken. Then the quantile treatment response function $q(d, x, \tau)$, the $\tau$-quantile of the potential outcome under treatment $d$ given covariates $x$, satisfies

$$
P[Y \le q(D, X, \tau) \mid X, Z] = P[Y < q(D, X, \tau) \mid X, Z] = \tau
$$

almost surely for every $\tau \in (0, 1)$.

## Idea

Rank invariance, or its weaker form rank similarity, keeps an individual's position in the outcome distribution comparable across treatment states, so the event "the outcome is below the $\tau$-quantile of its potential outcome" has probability $\tau$ whatever treatment is selected. The result gives a causal foundation for nonlinear quantile moment conditions; it is stated here for a binary treatment, and the source also treats discrete and continuous treatments.

## Statements

- [Main testable implication of the IVQR model](ivqr-main-testable-implication.md)
- [The instrumental quantile treatment effects model](ivqr-model.md): conditions A1–A5

## Sources

- V. Chernozhukov and C. Hansen, "An IV model of quantile treatment effects", *Econometrica* 73(1):245–261, 2005, <https://doi.org/10.1111/j.1468-0262.2005.00570.x>, Section 2.
