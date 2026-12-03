# Confidence regions for the identified set by step-down multiple testing

A random set covers the identified set $\Theta_0(P)$ exactly when no true hypothesis $H_\theta : \theta \in \Theta_0(P)$ is rejected, so its coverage probability is one minus a familywise error rate; for the step-down procedure with monotone critical values, that error rate is at most the probability that the supremum of the statistic over $\Theta_0(P)$ exceeds the critical value for $\Theta_0(P)$, and when this probability has limit superior at most $\alpha$ the region covers the identified set with asymptotic probability at least $1 - \alpha$.

## Idea

Covering a whole set of parameter values is a multiple-testing problem with one hypothesis per value. A single critical value for all of $\Theta$ is valid but conservative; the step-down method recomputes the critical value on the surviving set, shrinking the region without losing coverage, because a false rejection can only happen while the whole identified set still survives. The result needs no preliminary estimate of the identified set and holds in a general class of partially identified models defined by an objective function, including moment inequality models.

## Statements

- [Coverage of the identified set by the step-down confidence region](stepdown-fwer-bound.md)
- [Familywise error rate and the step-down confidence region for an identified set](stepdown-confidence-region.md): the procedure

## Sources

- J. P. Romano and A. M. Shaikh, "Inference for the identified set in partially identified econometric models", *Econometrica* 78(1):169–211, 2010, <https://doi.org/10.3982/ECTA6706>, Section 2.1.
