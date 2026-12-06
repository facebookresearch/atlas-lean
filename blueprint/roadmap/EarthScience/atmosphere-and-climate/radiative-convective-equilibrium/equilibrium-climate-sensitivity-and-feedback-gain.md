# Equilibrium climate sensitivity and the feedback gain

Under the linear climate feedback decomposition with negative Planck feedback, a finite stable equilibrium climate sensitivity exists if and only if the total feedback gain satisfies $g < 1$, and it is then $\Delta T_0 / (1 - g)$.

Let $\lambda_P < 0$ be the [Planck radiative feedback parameter](planck-radiative-feedback.md), let $\Delta F_{2\times} > 0$ be the radiative forcing for doubled $\mathrm{CO}_2$ (as given by [logarithmic CO2 radiative forcing](exponential-band-wing-logarithmic-co2-forcing.md)), let $\Delta T_0 = -\Delta F_{2\times}/\lambda_P > 0$ be the no-feedback warming, and let $\lambda = \lambda_P(1 - g)$ be the total feedback parameter from the [linear climate feedback decomposition](linear-climate-feedback-decomposition.md). Note the sign convention relative to the [two-box climate equilibrium](../two-box-climate-response/two-box-equilibrium.md), which writes positive damping $\lambda_{\mathrm{damp}} = -\lambda > 0$.

**Stability threshold and closed form.** The linear equilibrium balance $\Delta F_{2\times} + \lambda\,\Delta T = 0$ is linearly stable ($\lambda < 0$) if and only if $g < 1$. For every $g < 1$, the equilibrium climate sensitivity $\mathrm{ECS}(g)$ is

$$
\mathrm{ECS}(g) = -\frac{\Delta F_{2\times}}{\lambda} = \frac{\Delta T_0}{1 - g}.
$$

## Expansion

**Monotonicity, convexity and Jensen asymmetry, derived here.** These follow from the closed form by calculus and Jensen's inequality; the cited sources do not state them in this form. On $(-\infty, 1)$, $\mathrm{ECS}(g)$ is smooth with strictly positive first and second derivatives,

$$
\mathrm{ECS}'(g) = \frac{\Delta T_0}{(1 - g)^2} > 0, \qquad \mathrm{ECS}''(g) = \frac{2\Delta T_0}{(1 - g)^3} > 0,
$$

and $\lim_{g \to 1^-} \mathrm{ECS}(g) = +\infty$. Consequently, for any nondegenerate random variable $g$ supported in $(-\infty, 1)$ whose distribution is symmetric about a finite mean $\bar{g} = \mathbb{E}[g]$, strict monotonicity implies that $\mathrm{ECS}(\bar{g})$ is a median of $\mathrm{ECS}(g)$, while strict convexity and Jensen's inequality imply that the expectation $\mathbb{E}[\mathrm{ECS}(g)]$ (finite or $+\infty$) strictly exceeds $\mathrm{ECS}(\bar{g})$.

## Depends on

- [Planck radiative feedback parameter](planck-radiative-feedback.md)
- [Linear climate feedback decomposition and feedback gain](linear-climate-feedback-decomposition.md)
- [Logarithmic CO2 radiative forcing from exponential absorption band wings](exponential-band-wing-logarithmic-co2-forcing.md)
- [The two-box equilibrium has both temperatures equal to F/λ](../two-box-climate-response/two-box-equilibrium.md)

## Proof depends on

- [Linear climate feedback decomposition and feedback gain](linear-climate-feedback-decomposition.md)
- [The two-box equilibrium has both temperatures equal to F/λ](../two-box-climate-response/two-box-equilibrium.md)

## Sources

- G. H. Roe and M. B. Baker, *Why is climate sensitivity so unpredictable?*, Science 318(5850) (2007), 629–632, [DOI:10.1126/science.1144735](https://doi.org/10.1126/science.1144735).
- G. Roe, *Feedbacks, timescales, and seeing red*, Annu. Rev. Earth Planet. Sci. 37 (2009), 93–115, Section 2, [DOI:10.1146/annurev.earth.061008.134734](https://doi.org/10.1146/annurev.earth.061008.134734).
- S. C. Sherwood et al., *An assessment of Earth's climate sensitivity using multiple lines of evidence*, Rev. Geophys. 58(4) (2020), e2019RG000678, Section 2, [DOI:10.1029/2019RG000678](https://doi.org/10.1029/2019RG000678).
