# Benefit through a linear statistic of the belief

In [the model of Bayesian persuasion](bayesian-persuasion-with-signals.md), suppose $T : \Delta(\Omega) \to \mathbb{R}^k$ is the restriction of a linear map and $\tilde v : T(\Delta(\Omega)) \to \mathbb{R}$ satisfies $\hat v(\mu) = \tilde v(T\mu)$, and let $\tilde V$ be the concave closure of $\tilde v$ on $T(\Delta(\Omega))$. Then the Sender benefits from persuasion if and only if $\tilde V(T\mu_0) > \tilde v(T\mu_0)$. In particular, if $\Omega \subseteq \mathbb{R}$ and $\hat v(\mu)$ depends only on $\mathbb{E}_\mu[\omega]$, the Sender benefits if and only if the concave closure of $\tilde v$ at $\mathbb{E}_{\mu_0}[\omega]$ exceeds $\tilde v(\mathbb{E}_{\mu_0}[\omega])$.

## Proof sketch

If $\tilde V(T\mu_0) \le \tilde v(T\mu_0)$, then for Bayes-plausible $\tau$,

$$
\sum_\mu \tau(\mu)\hat v(\mu) = \sum_\mu \tau(\mu)\tilde v(T\mu) \le \tilde V(T\mu_0) \le \hat v(\mu_0),
$$

since $\sum_\mu \tau(\mu)T\mu = T\mu_0$. Conversely, pick points $t_i = T\mu_i$ and weights $\gamma_i$ with $\sum_i \gamma_i t_i = T\mu_0$ and $\sum_i \gamma_i \tilde v(t_i) > \tilde v(T\mu_0)$, and let $\mu_a = \sum_i \gamma_i\mu_i$, so $T\mu_a = T\mu_0$. Since $\mu_0$ is interior, $\mu_0 = \lambda\mu_a + (1 - \lambda)\mu_b$ for a belief $\mu_b$ and $\lambda \in (0, 1)$, and linearity gives $T\mu_b = T\mu_0$, so $\hat v(\mu_b) = \hat v(\mu_0)$. The Bayes-plausible distribution with weights $\lambda\gamma_i$ on $\mu_i$ and $1 - \lambda$ on $\mu_b$ has value

$$
\lambda\sum_i\gamma_i\tilde v(t_i) + (1 - \lambda)\tilde v(T\mu_0) > \hat v(\mu_0),
$$

and [the concave closure result](the-value-of-persuasion-is-the-concave-closure-at-the-prior.md) applies.

## Depends on

- [Bayesian persuasion with signals](bayesian-persuasion-with-signals.md)

## Proof depends on

- [The value of persuasion is the concave closure at the prior](the-value-of-persuasion-is-the-concave-closure-at-the-prior.md)

## Sources

- E. Kamenica and M. Gentzkow, "Bayesian persuasion", *American Economic Review* 101(6) (2011), 2590–2615, <https://doi.org/10.1257/aer.101.6.2590>: Section II, Proposition 3 (p. 2602) and footnote 13, and Appendix C, Proposition 6 with its proof (p. 2611). This page takes $\tilde v$ and its concave closure on the image of $T$.
