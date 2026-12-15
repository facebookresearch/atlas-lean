# Carbonate-alkalinity approximation of the Revelle buffer factor

In the seawater carbonate-alkalinity approximation with $\frac{1}{2}\mathrm{Alk} < \mathrm{DIC} < \mathrm{Alk}$, the Revelle buffer factor is approximated from the approximate carbonate mass and alkalinity balances.

In the oceanic pH range where water self-ionization is negligible relative to carbonate alkalinity and dissolved $\mathrm{CO}_2^*$ is a small fraction of $\mathrm{DIC} = C > 0$, approximate the [carbonate mass and alkalinity balances](revelle-buffer-factor-from-alkalinity.md) by $C = [\mathrm{HCO}_3^-] + [\mathrm{CO}_3^{2-}]$ and $A = [\mathrm{HCO}_3^-] + 2[\mathrm{CO}_3^{2-}]$ with $A/2 < C < A$, so that $[\mathrm{HCO}_3^-] = 2C - A > 0$, $[\mathrm{CO}_3^{2-}] = A - C > 0$, and mass action fixes $[\mathrm{CO}_2^*] = \frac{K_2}{K_1}\frac{(2C - A)^2}{A - C}$.

The **carbonate-alkalinity approximation of the Revelle buffer factor** is $R_{\mathrm{approx}} := (\partial \ln [\mathrm{CO}_2^*] / \partial \ln C)_A$ for this expression. Set the dimensionless ratio $x = C/A \in (1/2, 1)$.

## Depends on

- [Revelle buffer factor at fixed alkalinity](revelle-buffer-factor-from-alkalinity.md)

## Proof depends on

- [Revelle buffer factor at fixed alkalinity](revelle-buffer-factor-from-alkalinity.md)

## Sources

- J. L. Sarmiento and N. Gruber, *Ocean Biogeochemical Dynamics*, Princeton University Press (2006), Section 8.3, [DOI:10.2307/j.ctt3fgxqx](https://doi.org/10.2307/j.ctt3fgxqx).
- E. S. Egleston, C. L. Sabine, and F. M. M. Morel, *Revelle revisited: Buffer factors that quantify the response of ocean chemistry to changes in DIC and alkalinity*, Global Biogeochem. Cycles 24(1) (2010), GB1002, [DOI:10.1029/2008GB003407](https://doi.org/10.1029/2008GB003407).
