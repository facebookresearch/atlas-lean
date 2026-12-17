# Cahalan–North slope-stability theorem for diffusive energy-balance models

In the one-dimensional diffusive Budyko–Sellers energy-balance model with a monotonic equator-to-pole temperature profile and step ice-albedo feedback, the sign of the slope $dQ/dx_s$ along a smooth branch of symmetric steady states determines linear stability to symmetric perturbations.

Consider a $C^1$ branch of hemispherically symmetric steady states $(T_{\mathrm{eq}}(\cdot; x_s), Q(x_s))$ of the [one-dimensional diffusive Budyko–Sellers model](one-dimensional-diffusive-budyko-sellers-ebm.md) with $C, D, A, B > 0$, $0 < a_i < a_f \le 1$, smooth even insolation $s(x) > 0$, and a unique interior ice line $x_s \in (0, 1)$ where $T_{\mathrm{eq}}(x_s; x_s) = T_{\mathrm{ice}}$ and $T_{\mathrm{eq}}'(x_s; x_s) < 0$. Linearizing about $(T_{\mathrm{eq}}, x_s)$ for hemispherically symmetric (even) perturbations $\eta(x) e^{\lambda t}$ yields the Sturm–Liouville eigenvalue problem with a delta-function ice-edge feedback term:

$$
-\frac{d}{dx}\!\left(D(1 - x^2)\frac{d\eta}{dx}\right) + \bigl(B + C\lambda\bigr)\eta - \frac{Q\,s(x_s)(a_f - a_i)}{|T_{\mathrm{eq}}'(x_s)|}\,\delta(x - x_s)\,\eta(x_s) = 0,
$$

with $\eta'(0) = 0$ and $(1 - x^2)\eta'(x) \to 0$ as $x \to 1^-$.

**Real spectrum and at most one unstable mode.** All eigenvalues $\lambda$ of the linearized operator on symmetric perturbations are real, and at most one eigenvalue can be positive.

**Slope-stability criterion.** At any point along the steady-state branch with $Q(x_s) > 0$, the leading eigenvalue $\lambda_0$ vanishes if and only if $Q'(x_s) = 0$; it satisfies $\lambda_0 < 0$ (linearly stable to symmetric perturbations) if and only if $Q'(x_s) > 0$, and $\lambda_0 > 0$ (linearly unstable) if and only if $Q'(x_s) < 0$.

With the coordinate convention $x_s = \sin\varphi_s$, $x_s$ increases toward the pole (retreating ice cap): thus a stable climate branch has $dx_s/dQ > 0$ (warming melts ice and pushes the ice line poleward), whereas an unstable branch has $dx_s/dQ < 0$ (warming would require an expanding ice cap).

## Depends on

- [One-dimensional diffusive Budyko–Sellers energy-balance model](one-dimensional-diffusive-budyko-sellers-ebm.md)

## Proof depends on

- [One-dimensional diffusive Budyko–Sellers energy-balance model](one-dimensional-diffusive-budyko-sellers-ebm.md)

## Sources

- R. F. Cahalan and G. R. North, *A stability theorem for energy-balance climate models*, J. Atmos. Sci. 36(7) (1979), 1178–1188, Section 3, [DOI:10.1175/1520-0469(1979)036<1178:ASTFEB>2.0.CO;2](https://doi.org/10.1175/1520-0469(1979)036<1178:ASTFEB>2.0.CO;2).
- G. R. North and K.-Y. Kim, *Energy Balance Climate Models*, Wiley-VCH (2017), Section 7.3, [DOI:10.1002/9783527698844](https://doi.org/10.1002/9783527698844).
