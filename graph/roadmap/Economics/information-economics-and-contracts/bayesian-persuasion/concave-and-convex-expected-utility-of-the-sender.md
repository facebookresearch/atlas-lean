# Concave and convex expected utility of the Sender

In [the model of Bayesian persuasion](bayesian-persuasion-with-signals.md), if $\hat v$ is concave, the Sender does not benefit from persuasion for any prior; if $\hat v$ is convex and not concave, the Sender benefits from persuasion for every prior in the interior of $\Delta(\Omega)$.

## Proof sketch

If $\hat v$ is concave, [the finite Jensen inequality](../../../MeasureTheory/integration/jensen-s-inequality-for-integrals/jensen-s-inequality/finite-jensen-inequality-for-concave-functions.md) gives $\sum_\mu \tau(\mu)\hat v(\mu) \le \hat v(\mu_0)$ for every Bayes-plausible $\tau$, so by [the characterization of benefit](the-value-of-persuasion-is-the-concave-closure-at-the-prior.md) the Sender does not benefit. If $\hat v$ is convex and not concave, pick $\mu_a, \mu_b$ and $\lambda \in (0, 1)$ with $\hat v(\mu_c) < \lambda \hat v(\mu_a) + (1 - \lambda)\hat v(\mu_b)$ for $\mu_c = \lambda\mu_a + (1 - \lambda)\mu_b$. Since $\mu_0$ is interior, $\mu_0 = \gamma\mu_c + (1 - \gamma)\mu_d$ for some belief $\mu_d$ and $\gamma \in (0, 1)$, and convexity gives

$$
\hat v(\mu_0) \le \gamma\hat v(\mu_c) + (1 - \gamma)\hat v(\mu_d) < \gamma\lambda\hat v(\mu_a) + \gamma(1 - \lambda)\hat v(\mu_b) + (1 - \gamma)\hat v(\mu_d).
$$

The distribution putting these weights on $\mu_a, \mu_b, \mu_d$ is Bayes-plausible.

## Depends on

- [Bayesian persuasion with signals](bayesian-persuasion-with-signals.md)

## Proof depends on

- [The value of persuasion is the concave closure at the prior](the-value-of-persuasion-is-the-concave-closure-at-the-prior.md)
- [Finite Jensen inequality for concave functions](../../../MeasureTheory/integration/jensen-s-inequality-for-integrals/jensen-s-inequality/finite-jensen-inequality-for-concave-functions.md)

## Sources

- E. Kamenica and M. Gentzkow, "Bayesian persuasion", *American Economic Review* 101(6) (2011), 2590–2615, <https://doi.org/10.1257/aer.101.6.2590>: Section II, Remark 1 (p. 2600).
