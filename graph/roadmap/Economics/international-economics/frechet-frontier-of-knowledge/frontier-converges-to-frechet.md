# The frontier of knowledge converges to a Fréchet distribution

Let $\theta > 0$ and $\beta$ be real numbers. For each time $t \in \mathbb R$ let $F_t$ (the *frontier of knowledge*: the fraction of goods whose best productivity is at most $q$) and $G_t$ (the *source distribution* of insights) be distribution functions on $(0, \infty)$ with $F_t(q) > 0$ for every $q > 0$ (so that $\ln F_t(q)$ is defined), and let $A_t(z) = \alpha_t z^{-\theta}$, with $\alpha_t > 0$, be the arrival rate of ideas whose original component exceeds $z > 0$. A new idea combining an original component $z$ with an insight $q'$ drawn from $G_t$ has productivity $z q'^{\beta}$, so that the frontier evolves by

$$\frac{d}{dt} \ln F_t(q) = -\int_0^\infty A_t\bigl(q/q'^{\beta}\bigr) \, dG_t(q') \qquad (q > 0).$$

Suppose that for every $t$, $\lim_{q \to \infty} q^{\beta\theta} [1 - G_t(q)] = 0$.

**Theorem.**

1. For every $t$ and $q > 0$, $\displaystyle \frac{d}{dt} \ln F_t(q)$ ${}= -\alpha_t q^{-\theta} \int_0^\infty x^{\beta\theta} \, dG_t(x).$
2. Put

    $$\lambda_t = \int_{-\infty}^{t} \alpha_\tau \int_0^\infty x^{\beta\theta} \, dG_\tau(x) \, d\tau$$

    and suppose it is finite for every $t$. If $\lambda_t \to \infty$ as $t \to \infty$, then for every $q > 0$

$$\lim_{t \to \infty} F_t\bigl(\lambda_t^{1/\theta} q\bigr) = e^{-q^{-\theta}}.$$

Whatever the initial frontier and the source distributions, the suitably rescaled frontier thus becomes Fréchet with shape $\theta$, the tail exponent of the original components, while the source distribution affects only the scale $\lambda_t$ through its $\beta\theta$ moment.

**Proof (the source's).** Under the power law,

$$\int_0^\infty A_t(q/q'^{\beta}) \, dG_t(q') = \alpha_t q^{-\theta} \int_0^\infty q'^{\beta\theta} \, dG_t(q'),$$

so the evolution equation becomes part 1. Integrating part 1 in $t$ from $0$ gives $F_t(q) = F_0(q) e^{-(\lambda_t - \lambda_0) q^{-\theta}}$, hence

$$F_t(\lambda_t^{1/\theta} q) = F_0(\lambda_t^{1/\theta} q) \, e^{-(1 - \lambda_0/\lambda_t) q^{-\theta}}.$$

As $\lambda_t \to \infty$, the first factor tends to $1$ because $F_0$ is a distribution function, and the second tends to $e^{-q^{-\theta}}$.

## Depends on

No page: the statement is self-contained.

## Proof depends on

No page: the proof integrates the linear differential equation for $\ln F_t(q)$ in $t$ and passes to the limit, as shown above.

## Sources

- F. J. Buera and E. Oberfield, "The global diffusion of ideas", *Econometrica* 88(1):83–114, 2020, <https://doi.org/10.3982/ECTA14044>: Section 2, the evolution equation (2), Assumption 1 and Proposition 1 with equation (3) (proof in the paper's appendix). (Read in the published version.)
