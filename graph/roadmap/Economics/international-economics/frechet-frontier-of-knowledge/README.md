# Fréchet frontier of knowledge

If a new idea has productivity $zq'^{\beta}$, combining a power-law original component $z$, arriving at rate $\alpha_t z^{-\theta}$ above $z$ ($\theta > 0$, $\alpha_t > 0$), with an insight $q'$ drawn from a source distribution $G_t$ on $(0, \infty)$ with $q^{\beta\theta}[1 - G_t(q)] \to 0$ as $q \to \infty$, and if the accumulated scale

$$\lambda_t = \int_{-\infty}^t \alpha_\tau\int_0^\infty x^{\beta\theta}\,dG_\tau(x)\,d\tau$$

is finite and tends to infinity, then for any initial frontier the frontier of knowledge rescaled by $\lambda_t^{1/\theta}$ converges to the Fréchet distribution $e^{-q^{-\theta}}$.

## Idea

This explains, rather than assumes, the Fréchet productivity distributions behind the Eaton–Kortum model. The probability that no idea above $q$ has arrived multiplies over time, and each increment contributes a factor $e^{-c\,q^{-\theta}}$ because the original components have a power-law tail; the insights shift only the scale, through their $\beta\theta$ moment.

## Statements

- [The frontier of knowledge converges to a Fréchet distribution](frontier-converges-to-frechet.md): the main statement.
- [A Fréchet frontier of knowledge stays Fréchet](frechet-frontier-is-preserved.md)

## Sources

- F. J. Buera and E. Oberfield, "The global diffusion of ideas", *Econometrica* 88(1):83–114, 2020, <https://doi.org/10.3982/ECTA14044>, Section 2.
