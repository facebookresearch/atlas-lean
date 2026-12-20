# Bellman solutions for adopting emission reduction when the pollutant does not decay

Consider the setting of [Model of the optimal timing of an irreversible emission reduction](emission-reduction-timing-model.md) with no natural decay of the pollutant, $\delta = 0$.

**Theorem.**

The function

$$
W^A(\theta, M) = -\frac{\theta M^2}{r - \alpha} - \frac{\sigma_2^2\theta}{(r - \alpha)^2}
$$

solves the Bellman equation of the adopt region. For constants $a$, $\gamma$ and $\eta$, the function

$$
W^N(\theta, M) = a\,\theta^\gamma e^{\eta M} - \frac{\theta M^2}{r - \alpha} - \frac{2\beta^2 E_0^2\theta}{(r - \alpha)^3} - \frac{2\beta E_0\theta M}{(r - \alpha)^2} - \frac{\sigma_2^2\theta}{(r - \alpha)^2}
$$

solves the Bellman equation of the no-adopt region if and only if $a = 0$ or

$$
r = \alpha\gamma + \tfrac12\sigma_1^2\gamma(\gamma - 1) + \tfrac12\sigma_2^2\eta^2 + \beta E_0\eta.
$$

The published equation (39) displays the term $2\beta^2E_0^2\theta$ over $(r - \alpha)^2$, whereas equations (41)–(42) carry the $(r - \alpha)^3$ denominator.

The source then fixes $M$, chooses $\gamma$, $\eta$ and $a$ to solve the characteristic equation, and imposes value matching and smooth pasting to obtain a candidate threshold $\theta^\ast(M)$ for adopting the policy. That construction is not restated here.

## Depends on

- [Model of the optimal timing of an irreversible emission reduction](emission-reduction-timing-model.md)
- [Bellman equation before adoption](bellman-equation-before-adoption.md)
- [Bellman equation after adoption](bellman-equation-after-adoption.md)

## Proof depends on

None.

## Sources

- R. S. Pindyck, "Optimal timing problems in environmental economics", *Journal of Economic Dynamics and Control* 26(9–10):1677–1697, 2002, <https://doi.org/10.1016/S0165-1889(01)00090-2>; published version on the author's website: Section 3.1, equations (38)–(47) and footnotes 10–11, read from page images.
