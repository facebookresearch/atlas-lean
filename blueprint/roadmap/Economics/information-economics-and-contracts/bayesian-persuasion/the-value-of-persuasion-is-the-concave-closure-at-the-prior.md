# The value of persuasion is the concave closure at the prior

In [the model of Bayesian persuasion](bayesian-persuasion-with-signals.md):

1. the Sender benefits from persuasion if and only if some Bayes-plausible distribution of posteriors $\tau$ has $\sum_\mu \tau(\mu)\hat v(\mu) > \hat v(\mu_0)$;
2. the supremum of the values of signals is $V(\mu_0)$, and the Sender benefits from persuasion if and only if $V(\mu_0) > \hat v(\mu_0)$.

## Proof sketch

By [the reduction to Bayes-plausible distributions](signals-reduce-to-bayes-plausible-distributions-of-posteriors.md), the values of signals are exactly the numbers $\sum_\mu \tau(\mu)\hat v(\mu)$ for Bayes-plausible $\tau$, which gives 1. A point $(\mu_0, z)$ lies in the convex hull of the graph of $\hat v$ exactly when $z = \sum_\mu \tau(\mu)\hat v(\mu)$ for a finite-support $\tau$ with mean $\mu_0$, so the supremum of these values is $V(\mu_0)$, and 2 follows from 1.

## Depends on

- [Bayesian persuasion with signals](bayesian-persuasion-with-signals.md)

## Proof depends on

- [Signals reduce to Bayes-plausible distributions of posteriors](signals-reduce-to-bayes-plausible-distributions-of-posteriors.md)

## Sources

- E. Kamenica and M. Gentzkow, "Bayesian persuasion", *American Economic Review* 101(6) (2011), 2590–2615, <https://doi.org/10.1257/aer.101.6.2590>: Section I.B, Corollaries 1 and 2 (pp. 2596–2597). That an optimal signal exists is [a separate result](an-optimal-signal-exists.md).
