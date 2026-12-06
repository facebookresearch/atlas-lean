# Revelle buffer factor from closed carbonate alkalinity equilibrium

In the ideal closed carbonate–water seawater system at fixed alkalinity, temperature and salinity, the Revelle buffer factor is the logarithmic sensitivity of $p\mathrm{CO}_2$ to dissolved inorganic carbon.

Let $K_1, K_2, K_w > 0$ be dissociation constants, let $C = \mathrm{DIC} > 0$ be total dissolved inorganic carbon, let $A_0 \in \mathbb{R}$ be fixed total alkalinity, and let $h = h(C) > 0$ be the unique hydrogen-ion root of the [alkalinity equation](../../../Chemistry/solutions-and-aqueous-equilibria/carbonate-speciation-and-alkalinity/alkalinity-unique-root.md)

$$
\mathrm{Alk}(h, C) := C\,\frac{K_1 h + 2 K_1 K_2}{Z(h)} + \frac{K_w}{h} - h = A_0, \qquad Z(h) := h^2 + K_1 h + K_1 K_2,
$$

where the [three carbonate species](../../../Chemistry/solutions-and-aqueous-equilibria/carbonate-speciation-and-alkalinity/carbonate-species-sum.md) include dissolved aqueous carbon dioxide $[\mathrm{CO}_2^*] = C h^2 / Z(h)$ proportional to atmospheric $p\mathrm{CO}_2$ via [Henry's law](../../../Chemistry/solutions-and-aqueous-equilibria/henry-s-law/henry-doubling.md).

The **Revelle buffer factor** is the logarithmic sensitivity of $p\mathrm{CO}_2$ (equivalently $[\mathrm{CO}_2^*]$) to $\mathrm{DIC}$ at fixed alkalinity, $R := (\partial \ln p\mathrm{CO}_2 / \partial \ln \mathrm{DIC})_{\mathrm{Alk}}$.

## Depends on

- [The alkalinity equation has exactly one positive root](../../../Chemistry/solutions-and-aqueous-equilibria/carbonate-speciation-and-alkalinity/alkalinity-unique-root.md)
- [Alkalinity is strictly decreasing in the hydrogen-ion concentration](../../../Chemistry/solutions-and-aqueous-equilibria/carbonate-speciation-and-alkalinity/alkalinity-strict-anti-on.md)
- [The three carbonate species sum to the total dissolved carbon](../../../Chemistry/solutions-and-aqueous-equilibria/carbonate-speciation-and-alkalinity/carbonate-species-sum.md)
- [Doubling the partial pressure doubles the dissolved concentration](../../../Chemistry/solutions-and-aqueous-equilibria/henry-s-law/henry-doubling.md)

## Proof depends on

- [The alkalinity equation has exactly one positive root](../../../Chemistry/solutions-and-aqueous-equilibria/carbonate-speciation-and-alkalinity/alkalinity-unique-root.md)
- [Alkalinity is strictly decreasing in the hydrogen-ion concentration](../../../Chemistry/solutions-and-aqueous-equilibria/carbonate-speciation-and-alkalinity/alkalinity-strict-anti-on.md)
- [The three carbonate species sum to the total dissolved carbon](../../../Chemistry/solutions-and-aqueous-equilibria/carbonate-speciation-and-alkalinity/carbonate-species-sum.md)

## Expansion

Derived here, not stated in the cited sources:

**Acidification derivative.** Differentiating $\mathrm{Alk}(h, C)$ gives $\partial_C \mathrm{Alk} = (K_1 h + 2 K_1 K_2)/Z(h) > 0$ and

$$
\partial_h \mathrm{Alk} = -C\,\frac{K_1 h^2 + 4 K_1 K_2 h + K_1^2 K_2}{Z(h)^2} - \frac{K_w}{h^2} - 1 < 0,
$$

strengthening [alkalinity strict monotonicity](../../../Chemistry/solutions-and-aqueous-equilibria/carbonate-speciation-and-alkalinity/alkalinity-strict-anti-on.md). By the implicit function theorem, $h \in C^\infty((0, \infty))$ with

$$
\frac{dh}{dC} = -\frac{\partial_C \mathrm{Alk}}{\partial_h \mathrm{Alk}} > 0.
$$

**Exact Revelle buffer factor.** Defining the **Revelle buffer factor** $R$ as the logarithmic sensitivity of $p\mathrm{CO}_2$ (equivalently $[\mathrm{CO}_2^*]$) to $\mathrm{DIC}$ at fixed alkalinity gives

$$
R := \left(\frac{\partial \ln p\mathrm{CO}_2}{\partial \ln \mathrm{DIC}}\right)_{\mathrm{Alk}} = \frac{C}{[\mathrm{CO}_2^*]}\frac{d[\mathrm{CO}_2^*]}{dC} = 1 + C\,\frac{dh}{dC}\,\frac{K_1 h + 2 K_1 K_2}{h\,Z(h)} > 1.
$$

Because $R > 1$ (typically $R \approx 10$ in pre-industrial surface seawater), a $10\%$ fractional rise in atmospheric $p\mathrm{CO}_2$ increases equilibrium surface oceanic $\mathrm{DIC}$ by only about $1\%$.

## Sources

- R. Revelle and H. E. Suess, *Carbon dioxide exchange between atmosphere and ocean and the question of an increase of atmospheric CO2 during the past decades*, Tellus 9(1) (1957), 18–27, [DOI:10.3402/tellusa.v9i1.9075](https://doi.org/10.3402/tellusa.v9i1.9075).
- J. L. Sarmiento and N. Gruber, *Ocean Biogeochemical Dynamics*, Princeton University Press (2006), Section 8.3, [DOI:10.2307/j.ctt3fgxqx](https://doi.org/10.2307/j.ctt3fgxqx).
- E. S. Egleston, C. L. Sabine, and F. M. M. Morel, *Revelle revisited: Buffer factors that quantify the response of ocean chemistry to changes in DIC and alkalinity*, Global Biogeochem. Cycles 24(1) (2010), GB1002, [DOI:10.1029/2008GB003407](https://doi.org/10.1029/2008GB003407).
