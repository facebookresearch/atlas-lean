# Carbonate-alkalinity Revelle approximation and ocean carbon-uptake saturation

In the seawater carbonate-alkalinity approximation with $rac{1}{2}\mathrm{Alk} < \mathrm{DIC} < \mathrm{Alk}$, the Revelle buffer factor is computed from the approximate carbonate mass and alkalinity balances.

In the oceanic pH range where water self-ionization is negligible relative to carbonate alkalinity and dissolved $\mathrm{CO}_2^*$ is a small fraction of $\mathrm{DIC} = C > 0$, approximate the [carbonate mass and alkalinity balances](revelle-buffer-factor-from-alkalinity.md) by $C = [\mathrm{HCO}_3^-] + [\mathrm{CO}_3^{2-}]$ and $A = [\mathrm{HCO}_3^-] + 2[\mathrm{CO}_3^{2-}]$ with $A/2 < C < A$, so that $[\mathrm{HCO}_3^-] = 2C - A > 0$, $[\mathrm{CO}_3^{2-}] = A - C > 0$, and mass action fixes $[\mathrm{CO}_2^*] = \frac{K_2}{K_1}\frac{(2C - A)^2}{A - C}$.

Set the dimensionless ratio $x = C/A \in (1/2, 1)$.

## Depends on

- [Revelle buffer factor from closed carbonate alkalinity equilibrium](revelle-buffer-factor-from-alkalinity.md)

## Proof depends on

- [Revelle buffer factor from closed carbonate alkalinity equilibrium](revelle-buffer-factor-from-alkalinity.md)

## Expansion

Derived here, not stated in the cited sources:

**Exact carbonate-approximation formula.** Differentiating $\ln[\mathrm{CO}_2^*] = \ln(K_2/K_1) + 2\ln(2C - A) - \ln(A - C)$ with respect to $\ln C$ at fixed $A$ gives

$$
R_{\mathrm{carb}}(x) = \frac{3 A C - 2 C^2}{(2C - A)(A - C)} = \frac{3x - 2x^2}{(2x - 1)(1 - x)} = 1 + \frac{2}{2x - 1} + \frac{1}{1 - x}.
$$

**Convexity, minimum, and uptake saturation.** On $(1/2, 1)$, $R_{\mathrm{carb}}$ is strictly convex ($R_{\mathrm{carb}}''(x) = 16/(2x - 1)^3 + 2/(1 - x)^3 > 0$), achieves its unique global minimum $R_{\mathrm{carb}}(3/4) = 9$ at $x = 3/4$ (where $[\mathrm{HCO}_3^-] = 2[\mathrm{CO}_3^{2-}]$), and is **strictly increasing on $(3/4, 1)$** with $R_{\mathrm{carb}}(x) \sim (1 - x)^{-1} \to +\infty$ as $x \to 1^-$.

Because modern surface seawater already sits at $x = \mathrm{DIC}/\mathrm{Alk} \approx 0.85\text{–}0.90 > 3/4$, anthropogenic carbon uptake strictly raises $R$ and weakens the ocean's incremental $\mathrm{CO}_2$ buffering capacity.

## Sources

- J. L. Sarmiento and N. Gruber, *Ocean Biogeochemical Dynamics*, Princeton University Press (2006), Section 8.3, [DOI:10.2307/j.ctt3fgxqx](https://doi.org/10.2307/j.ctt3fgxqx).
- E. S. Egleston, C. L. Sabine, and F. M. M. Morel, *Revelle revisited: Buffer factors that quantify the response of ocean chemistry to changes in DIC and alkalinity*, Global Biogeochem. Cycles 24(1) (2010), GB1002, [DOI:10.1029/2008GB003407](https://doi.org/10.1029/2008GB003407).
