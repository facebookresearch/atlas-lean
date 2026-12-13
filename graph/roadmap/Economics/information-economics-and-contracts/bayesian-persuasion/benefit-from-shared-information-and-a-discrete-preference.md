# Benefit from shared information and a discrete preference

In [the model of Bayesian persuasion](bayesian-persuasion-with-signals.md), say that the Receiver's preference is *discrete* at a belief $\mu$ if there is $\varepsilon > 0$ with

$$
\sum_\omega u(\hat a(\mu), \omega)\mu(\omega) > \sum_\omega u(a, \omega)\mu(\omega) + \varepsilon
$$

for every $a \ne \hat a(\mu)$. If there is information the Sender would share, in the sense of [the no-benefit result](no-benefit-without-information-the-sender-would-share.md), and the Receiver's preference is discrete at the prior, the Sender benefits from persuasion.

## Proof sketch

Since $u$ is bounded on the compact $A \times \Omega$, the expected utilities $\sum_\omega u(a, \omega)\mu(\omega)$ move by less than $\varepsilon/2$, uniformly in $a$, when $\mu$ moves little, so $a^*(\mu) = \{\hat a(\mu_0)\}$ and $\hat a(\mu) = \hat a(\mu_0)$ on a ball $B$ around $\mu_0$. Take $\mu_h$ with $\hat v(\mu_h) > \sum_\omega v(\hat a(\mu_0), \omega)\mu_h(\omega)$. Since $\mu_0$ is interior, the ray from $\mu_h$ through $\mu_0$ meets $B$ beyond $\mu_0$ at some $\mu_l$ with $\mu_0 = \gamma\mu_l + (1 - \gamma)\mu_h$, $\gamma \in (0, 1)$. Then

$$
\gamma\hat v(\mu_l) + (1 - \gamma)\hat v(\mu_h) > \sum_\omega v(\hat a(\mu_0), \omega)(\gamma\mu_l + (1 - \gamma)\mu_h)(\omega) = \hat v(\mu_0),
$$

by linearity in the belief for the fixed action $\hat a(\mu_0)$, and [the concave closure result](the-value-of-persuasion-is-the-concave-closure-at-the-prior.md) applies.

## Depends on

- [No benefit without information the Sender would share](no-benefit-without-information-the-sender-would-share.md)

## Proof depends on

- [The value of persuasion is the concave closure at the prior](the-value-of-persuasion-is-the-concave-closure-at-the-prior.md)

## Sources

- E. Kamenica and M. Gentzkow, "Bayesian persuasion", *American Economic Review* 101(6) (2011), 2590–2615, <https://doi.org/10.1257/aer.101.6.2590>: Section II, the definition of a discrete preference and Proposition 2, second sentence (p. 2601), with its proof in Appendix B (p. 2610).
