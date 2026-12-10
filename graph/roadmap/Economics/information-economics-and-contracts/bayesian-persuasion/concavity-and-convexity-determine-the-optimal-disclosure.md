# Concavity and convexity determine the optimal disclosure

In [the model of Bayesian persuasion](bayesian-persuasion-with-signals.md), a distribution of posteriors $\tau$ is *induced by an optimal signal* if some optimal signal induces it; by [the reduction to Bayes-plausible distributions](signals-reduce-to-bayes-plausible-distributions-of-posteriors.md) and [the existence of an optimal signal](an-optimal-signal-exists.md) such a $\tau$ is Bayes-plausible with $\sum_\mu \tau(\mu)\hat v(\mu) = V(\mu_0)$, and conversely every such $\tau$ is induced by an optimal signal. Then:

1. every belief $\mu$ in the support of a distribution induced by an optimal signal has $V(\mu) = \hat v(\mu)$;
2. if $\hat v$ is concave, the distribution $\delta_{\mu_0}$ (no disclosure) is induced by an optimal signal, and if $\hat v$ is strictly concave it is the only one;
3. if $\hat v$ is convex, the distribution supported on the point masses with $\tau(\delta_\omega) = \mu_0(\omega)$ (full disclosure) is induced by an optimal signal, and if $\hat v$ is strictly convex it is the only one.

## Proof sketch

For 1, if $V(\mu') > \hat v(\mu')$ for some $\mu'$ in the support of an optimal $\tau$, the definition of $V$ gives a finite-support distribution with mean $\mu'$ and value $z > \hat v(\mu')$; replacing the mass at $\mu'$ by it keeps $\tau$ Bayes-plausible and raises its value. For 2 and 3, [the finite Jensen inequality](../../../MeasureTheory/integration/jensen-s-inequality-for-integrals/jensen-s-inequality/finite-jensen-inequality-for-concave-functions.md) gives $\sum_\mu \tau(\mu)\hat v(\mu) \le \hat v(\mu_0)$ for concave $\hat v$, and $\hat v(\mu) \le \sum_\omega \mu(\omega)\hat v(\delta_\omega)$, summed against $\tau$, for convex $\hat v$. Under strict concavity, a $\tau$ with some $\mu_1 \ne \mu_0$ of weight $\lambda \in (0, 1)$ in its support splits as $\mu_0 = \lambda\mu_1 + (1 - \lambda)\mu'$ with $\mu' \ne \mu_1$, and Jensen for the rest followed by strict concavity gives value below $\hat v(\mu_0)$; under strict convexity, splitting a non-degenerate $\mu$ in the support into point masses strictly raises the value.

## Depends on

- [Bayesian persuasion with signals](bayesian-persuasion-with-signals.md)

## Proof depends on

- [An optimal signal exists](an-optimal-signal-exists.md)
- [Finite Jensen inequality for concave functions](../../../MeasureTheory/integration/jensen-s-inequality-for-integrals/jensen-s-inequality/finite-jensen-inequality-for-concave-functions.md)

## Sources

- E. Kamenica and M. Gentzkow, "Bayesian persuasion", *American Economic Review* 101(6) (2011), 2590–2615, <https://doi.org/10.1257/aer.101.6.2590>: Section III, the definitions of no and full disclosure and the observation on concave and convex $\hat v$ (p. 2602), and Appendix E, Lemma 2 (p. 2613).
