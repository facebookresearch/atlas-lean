# A Fréchet frontier of knowledge stays Fréchet

In the setting of [the frontier of knowledge converges to a Fréchet distribution](frontier-converges-to-frechet.md) (power-law arrivals $A_t(z) = \alpha_t z^{-\theta}$, $\theta > 0$, $\alpha_t > 0$, and $\lim_{q \to \infty} q^{\beta\theta}[1 - G_t(q)] = 0$ for every $t$), suppose the initial frontier is Fréchet, $F_0(q) = e^{-\lambda_0 q^{-\theta}}$ with $\lambda_0 > 0$.

**Theorem.** For every $t \ge 0$ and $q > 0$, $F_t(q) = e^{-\lambda_t q^{-\theta}}$, where the *stock of knowledge* $\lambda_t$ is the solution, with initial value $\lambda_0$, of

$$\dot\lambda_t = \alpha_t \int_0^\infty x^{\beta\theta} \, dG_t(x).$$

In particular, when insights are drawn from the domestic frontier itself, $G_t = F_t$, and $\beta \in [0, 1)$, this becomes $\dot\lambda_t = \alpha_t \Gamma(1 - \beta) \lambda_t^{\beta}$, with $\Gamma$ the gamma function.

**Proof.** Integrate the first part of the [convergence theorem](frontier-converges-to-frechet.md) from $0$ to $t$:

$$\ln F_t(q) = -\lambda_0 q^{-\theta} - q^{-\theta} \int_0^t \alpha_\tau \int x^{\beta\theta} dG_\tau \, d\tau.$$

For $G_t = F_t = e^{-\lambda_t q^{-\theta}}$,

$$\int_0^\infty x^{\beta\theta} \, dF_t(x) = \lambda_t^{\beta} \Gamma(1 - \beta),$$

finite for $\beta < 1$.

## Expansion

Statement prerequisites:

- [The frontier of knowledge converges to a Fréchet distribution](frontier-converges-to-frechet.md)

Proof prerequisites:

- [Change of variables in the Lebesgue integral on the line](../../../Analysis/real-functions/integration/change-of-variables-on-an-interval.md)
- [Euler's gamma integral](../../../Probability/distributions/continuous/gamma-distribution/gamma-moments/lintegral-rpow-mul-exp-neg-mul-ioi.md)

## Sources

- F. J. Buera and E. Oberfield, "The global diffusion of ideas", *Econometrica* 88(1):83–114, 2020, <https://doi.org/10.3982/ECTA14044>: Section 2, Assumption 2 and equation (4), and Assumption 3 with the example $G_t = F_t$. (Read in the published version.)
