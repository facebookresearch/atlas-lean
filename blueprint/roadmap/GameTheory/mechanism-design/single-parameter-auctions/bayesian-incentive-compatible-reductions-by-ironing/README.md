# Bayesian incentive compatible reductions by ironing

For single-parameter agents with independent values, any allocation algorithm can be turned into one that is Bayesian incentive compatible without losing expected welfare: wherever an agent's interim allocation rule fails to be monotone, the agent's value is replaced by a fresh draw from the same distribution restricted to an interval, which irons the rule while leaving every other agent's view unchanged.

## Idea

In quantile space, resampling over an interval replaces the cumulative allocation curve by a chord; choosing the intervals of its convex hull makes the rule monotone, and because the convex hull lies below the curve, allocation probability moves from lower to higher values.

## Statements

- [Every algorithm can be made Bayesian incentive compatible without loss](every-algorithm-can-be-made-bayesian-incentive-compatible-without-loss.md)
- [Bayesian single-parameter algorithm design](bayesian-single-parameter-algorithm-design.md)
- [Ironing an allocation rule by resampling](ironing-an-allocation-rule-by-resampling.md)
- [The ironed algorithm is monotone](the-ironed-algorithm-is-monotone.md)
- [Ironing by resampling does not lower welfare](ironing-by-resampling-does-not-lower-welfare.md)

## Sources

- Jason D. Hartline and Brendan Lucier, "Bayesian Algorithmic Mechanism Design", Proceedings of the 42nd ACM Symposium on Theory of Computing (STOC 2010), 301–310, doi:10.1145/1806689.1806732, Sections 2–3.
