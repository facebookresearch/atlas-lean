
# Stationary Bayesian equilibrium with firm-size independence and monotone beliefs

In the [labor market with firm dynamics and private productivity](labor-market-with-firm-dynamics-and-private-productivity.md), a firm's wage $w(x, \theta, G)$ and hire rate $h(x, \theta, G)$ do not depend on its size, and its value with $n$ employees is $n\,v(x, \theta, G)$ for a value per employee $v$. Workers form beliefs $\hat x(w', \theta, G)$ about the productivity of a firm offering $w'$, and beliefs are *monotone*: the posterior distribution of productivity given a higher wage first-order stochastically dominates the one given a lower wage. Each worker receives offers at rate $\lambda(\theta, G) = \int_0^1 \frac{h(x, \theta, G)}{G(x)}\, dG(x)$.

A *stationary Bayesian equilibrium with firm-size independence and monotone beliefs* is a tuple $\langle v, h, q, w, \hat x \rangle$ such that for all $x \in [0, 1]$ and all $(\theta, G)$:
- (value) $(r + \delta + \gamma + \alpha)\,v(x, \cdot) = \max_{w' \ge b,\, h' \ge 0} \bigl\{ p(x, \theta) + [h' v(x, \cdot) - p(x, \theta) c(h')] - [w' + q(w', \cdot)\, v(x, \cdot)] + \gamma \int_0^1 v(z, \cdot)\, d\Gamma_1(z \mid x) + \alpha \int v(x, \theta', \cdot)\, dH(\theta' \mid \theta) + \partial v/\partial t \bigr\}$, subject to the employment value of the offer being at least the value of unemployment, with the transversality condition $\lim_{t \to \infty} E_0[e^{-rt} v(x_t, \theta_t, G_t)] = 0$;
- (hiring) $c'(h(x, \cdot)) = v(x, \cdot)/p(x, \theta)$;
- (quits) $q(w', \theta, G) = \int_{\hat x(w', \cdot)}^1 \frac{h(z, \theta, G)}{G(z)}\, dG(z)$;
- (wages) $w(x, \cdot) = \arg\min_{w' \ge b} [\, w' + q(w', \cdot)\, v(x, \cdot) \,]$;
- (beliefs) $\hat x(w', \cdot)$ solves $w(\hat x, \cdot) = w'$ for $w' \in [b, w(1, \cdot)]$, with $\hat x = 0$ below $b$ and $\hat x = 1$ above $w(1, \cdot)$;
- (consistency) the aggregate state $(\theta, G)$ is a Markov process that evolves consistently with the hire and quit strategies.

## Depends on

- [Labor market with firm dynamics and privately known productivity](labor-market-with-firm-dynamics-and-private-productivity.md)

## Proof depends on

None: this page is a definition and states no result to prove.

## Sources
- M. G. Coles and D. T. Mortensen, "Equilibrium labor turnover, firm growth, and unemployment", *Econometrica* 84(1):347–363, 2016, <https://doi.org/10.3982/ECTA10700>: Section 3 (Bellman equation (3), transversality (4), hire rule (5), wage problem (6), the monotone-beliefs restriction and Lemma 2(iii) for beliefs) and Section 4 (offer arrival rate (8), quit rate (10), wage strategy (11) and the Definition of Equilibrium (Di)–(Dvi)).
