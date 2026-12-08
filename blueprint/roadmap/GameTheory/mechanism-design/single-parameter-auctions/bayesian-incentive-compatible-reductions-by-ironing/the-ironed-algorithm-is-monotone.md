# The ironed algorithm is monotone

The [ironed algorithm](ironing-an-allocation-rule-by-resampling.md) $\bar A$ is monotone: agent $i$'s interim allocation rule is $\bar x_i(v_i) = \bar g_i(F_i(v_i))$ with $\bar g_i = \bar G_i'$, which is non-decreasing.

## Proof sketch

Resampling within an interval replaces $g_i$ on that quantile interval by its average, that is $G_i$ by the chord; with the intervals of the convex hull this gives exactly $\bar G_i$, a convex function, whose derivative is non-decreasing. Resampling preserves the distribution of each agent's input, so the other agents' interim rules are unchanged.

## Depends on

- [Ironing an allocation rule by resampling](ironing-an-allocation-rule-by-resampling.md)
- [Bayesian single-parameter algorithm design](bayesian-single-parameter-algorithm-design.md)

## Proof depends on

None.

## Sources

- Jason D. Hartline and Brendan Lucier, "Bayesian Algorithmic Mechanism Design", Proceedings of the 42nd ACM Symposium on Theory of Computing (STOC 2010), 301–310, doi:10.1145/1806689.1806732, Section 3.2, Lemma 3.3 and its proof (p. 305).
