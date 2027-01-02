# A Fréchet frontier of knowledge stays Fréchet

Let $\theta, \beta, \lambda_0$ be real numbers with $\theta > 0$ and $\lambda_0 > 0$. For every real $t$, let $F_t$ and $G_t$ be probability measures on $(0, \infty)$, write $F_t(q)$ and $G_t(q)$ for their distribution functions, and let $\alpha_t > 0$. Assume that:

- $F_t(q) > 0$ for every real $t$ and every $q > 0$;
- $x \mapsto x^{\beta\theta}$ is integrable on $(0, \infty)$ under each $G_t$;
- for every $q > 0$, the function $s \mapsto \log F_s(q)$ is differentiable at every real $t$, with derivative $-\int_0^\infty \alpha_t \, (q/x^\beta)^{-\theta} \, dG_t(x)$;
- $\lim_{q \to \infty} q^{\beta\theta}[1 - G_t(q)] = 0$ for every real $t$;
- $F_0(q) = e^{-\lambda_0 q^{-\theta}}$ for every $q > 0$.

Define the *stock of knowledge*

$$\lambda_t = \lambda_0 + \int_0^t \alpha_\tau \int_0^\infty x^{\beta\theta} \, dG_\tau(x) \, d\tau.$$

**Theorem.** For every $t \ge 0$, $\lambda_t > 0$, $\lambda_t$ is differentiable with

$$\dot\lambda_t = \alpha_t \int_0^\infty x^{\beta\theta} \, dG_t(x),$$

and $F_t(q) = e^{-\lambda_t q^{-\theta}}$ for every $q > 0$. If moreover $0 \le \beta < 1$ and $G_t = F_t$ for every $t \ge 0$, then $\dot\lambda_t = \alpha_t \Gamma(1 - \beta) \lambda_t^{\beta}$ for every $t \ge 0$, with $\Gamma$ the gamma function.

## Expansion

Statement prerequisites:

- [The frontier of knowledge converges to a Fréchet distribution](frontier-converges-to-frechet.md)

Proof prerequisites:

- [Change of variables in the Lebesgue integral on the line](../../../Analysis/real-functions/integration/change-of-variables-on-an-interval.md)
- [Euler's gamma integral](../../../Probability/distributions/continuous/gamma-and-chi-square-laws/gamma-distribution/gamma-moments/lintegral-rpow-mul-exp-neg-mul-ioi.md)

## Sources

- F. J. Buera and E. Oberfield, "The global diffusion of ideas", *Econometrica* 88(1):83–114, 2020, <https://doi.org/10.3982/ECTA14044>: Section 2, Assumption 2 and equation (4), and Assumption 3 with the example $G_t = F_t$. (Read in the published version.)
