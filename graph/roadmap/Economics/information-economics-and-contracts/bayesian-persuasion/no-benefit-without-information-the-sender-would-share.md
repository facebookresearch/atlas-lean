# No benefit without information the Sender would share

In [the model of Bayesian persuasion](bayesian-persuasion-with-signals.md), say that *there is information the Sender would share* if some belief $\mu$ has $\hat v(\mu) > \sum_\omega v(\hat a(\mu_0), \omega)\mu(\omega)$. If there is no information the Sender would share, the Sender does not benefit from persuasion.

## Proof sketch

For every Bayes-plausible $\tau$,

$$
\sum_\mu \tau(\mu)\hat v(\mu) \le \sum_\mu \tau(\mu)\sum_\omega v(\hat a(\mu_0), \omega)\mu(\omega) = \sum_\omega v(\hat a(\mu_0), \omega)\mu_0(\omega) = \hat v(\mu_0),
$$

so by [the concave closure result](the-value-of-persuasion-is-the-concave-closure-at-the-prior.md) the Sender does not benefit.

## Depends on

- [Bayesian persuasion with signals](bayesian-persuasion-with-signals.md)

## Proof depends on

- [The value of persuasion is the concave closure at the prior](the-value-of-persuasion-is-the-concave-closure-at-the-prior.md)

## Sources

- E. Kamenica and M. Gentzkow, "Bayesian persuasion", *American Economic Review* 101(6) (2011), 2590–2615, <https://doi.org/10.1257/aer.101.6.2590>: Section II, condition (2) (p. 2600) and Proposition 2, first sentence (p. 2601).
