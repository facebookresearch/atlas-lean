# Affine survival transform for the limiting square-root intensity

Let $Q:[0,\infty)\to[0,\infty)$ be continuous, let $p=(\alpha,\bar\lambda,\sigma,\beta^C,\beta^S)$ be a portfolio type, and fix a deterministic initial intensity $x\ge 0$. On a filtered probability space with a standard Brownian motion $W$ relative to the filtration, let $\lambda^*$ be a nonnegative continuous adapted solution of the Itô equation

$$
d\lambda^*_s=\bigl(\alpha(\bar\lambda-\lambda^*_s)+Q(s)\bigr)\,ds+\sigma\sqrt{\lambda^*_s}\,dW_s,\qquad \lambda^*_0=x.
$$

For every $t\ge 0$,

$$
\mathbb E\!\left[\exp\!\left(-\int_0^t\lambda^*_s\,ds\right)\right]
=\exp\!\left(-x b_p(t)-\int_0^t b_p(t-r)\bigl(Q(r)+\alpha\bar\lambda\bigr)\,dr\right).
$$

## Depends on

- [Self-exciting default intensities in a large portfolio](self-exciting-default-intensities-in-a-large-portfolio.md)
- [Riccati coefficient for default survival](default-survival-riccati-coefficient.md)

## Proof depends on

None.

## Sources

- K. Giesecke, K. Spiliopoulos and R. B. Sowers, “Default clustering in large portfolios: typical events”, The Annals of Applied Probability 23(1) (2013), 348–385, doi:10.1214/12-AAP845, arXiv:1104.1773v3, equation (4.4) and the exponential-martingale calculation in the proof of Lemma 8.2, reprint p. 25.
