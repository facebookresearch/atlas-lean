# Mylius-Diekmann R0 versus r maximization in life-history evolution

Evolution maximizes lifetime reproductive success R0 when density acts as a common factor on lifetime reproduction, and maximizes the intrinsic growth rate r when density acts as an age-independent extra mortality.

Let a life history with strategy $\theta$ have survival $\ell(a; \theta, I)$ and fecundity $b(a; \theta, I)$ at age $a \ge 0$, depending on an environmental (density) variable $I$, with $R_0(\theta, I) = \int_0^\infty \ell(a; \theta, I)b(a; \theta, I)\,da$. A resident $\theta$ sets a stationary environment $I_\theta$ with $R_0(\theta, I_\theta) = 1$, and a rare mutant $\theta'$ invades iff $R_0(\theta', I_\theta) > 1$; $\theta$ is evolutionarily stable iff no $\theta'$ invades.

**Theorem (Mylius and Diekmann, 1995).** (i) If $R_0(\theta, I) = \varphi(I)\tilde R_0(\theta)$ with $\varphi > 0$ (density acts as a common factor on lifetime reproduction), then $R_0(\theta', I_\theta) = \tilde R_0(\theta')/\tilde R_0(\theta)$, so $\theta$ is evolutionarily stable iff it maximizes $\tilde R_0$. (ii) If $\ell(a; \theta, I) = e^{-\mu(I)a}\tilde\ell(a; \theta)$ and $b(a; \theta, I) = \tilde b(a; \theta)$ (density acts as age-independent additive mortality), then $\mu(I_\theta) = \tilde r(\theta)$ and $\theta$ is evolutionarily stable iff it maximizes $\tilde r$, where

$$
\int_0^\infty e^{-\tilde r(\theta)a}\,\tilde\ell(a; \theta)\,\tilde b(a; \theta)\,da = 1.
$$

For other forms of density dependence neither $R_0$ nor $r$ need be maximized, so the optimization criterion must be derived from the specific environmental feedback.

## Depends on

None.

## Proof depends on

- [Discrete Euler–Lotka equation](../../../../../Biology/population-dynamics/leslie-matrix-model/sum-fertility-mul-survivorship-div-pow-e.md)
- [Sharpe–Lotka–Feller renewal theorem](../../../../../Biology/population-dynamics/matrix-population-models/tendsto-exp-neg-mul-births.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Age-structured life histories, R0 and the Euler–Lotka equation for the intrinsic rate r.
2. Invasion criteria in the environment set by a resident at equilibrium.
3. The two cases: multiplicative density dependence gives R0 maximization, additive age-independent mortality gives r maximization.

## Sources

- [S. D. Mylius and O. Diekmann, *On evolutionarily stable life histories, optimization and the need to be specific about density dependence*, Oikos 74 (1995), 218-224](https://doi.org/10.2307/3545651)
