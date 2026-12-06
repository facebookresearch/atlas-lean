# Friedlingstein linear climate–carbon feedback decomposition and gain

In the linear Friedlingstein decomposition of coupled carbon–climate feedbacks, warming-induced weakening of land and ocean carbon sinks amplifies atmospheric $\mathrm{CO}_2$ retention by the exact feedback factor $1/(1 - g)$, where $g = -\alpha(\gamma_L + \gamma_O)/(1 + \beta_L + \beta_O)$.

Let $E > 0$ be cumulative anthropogenic carbon emissions partitioned across the [atmosphere–ocean–land budget](../carbon-cycle-reservoirs/carbon-atmosphere-ocean-land.md) as $\Delta C_A + \Delta C_L + \Delta C_O = E$. Model land and ocean carbon uptake linearly in terms of atmospheric carbon change $\Delta C_A$ and global warming $\Delta T$ via concentration–carbon sensitivities $\beta_L, \beta_O$ and climate–carbon sensitivities $\gamma_L, \gamma_O$:

$$
\Delta C_L = \beta_L \Delta C_A + \gamma_L \Delta T, \qquad \Delta C_O = \beta_O \Delta C_A + \gamma_O \Delta T,
$$

coupled to a linear climate response $\Delta T = \alpha \Delta C_A$ with $\alpha > 0$. Set $\beta = \beta_L + \beta_O$ and $\gamma = \gamma_L + \gamma_O$, assuming $1 + \beta > 0$.

**Uncoupled baseline ($\gamma = 0$).** With no climate effect on carbon sinks, $\Delta C_A^{\mathrm{u}} = E / (1 + \beta)$.

**Coupled gain identity.** Define the **climate–carbon feedback gain**

$$
g = -\frac{\alpha(\gamma_L + \gamma_O)}{1 + \beta_L + \beta_O} = -\frac{\alpha\gamma}{1 + \beta}.
$$

Whenever $g < 1$ (equivalently $-\alpha\gamma < 1 + \beta$), the coupled budget $(1 + \beta + \alpha\gamma)\Delta C_A^{\mathrm{c}} = E$ has the unique solution

$$
\Delta C_A^{\mathrm{c}} = \frac{\Delta C_A^{\mathrm{u}}}{1 - g} = \frac{E}{(1 + \beta)(1 - g)}.
$$

Thus net sink weakening under warming ($\gamma < 0$ together with $-\alpha\gamma < 1 + \beta$, so $0 < g < 1$) strictly raises the coupled [airborne fraction](cumulative-emissions-and-airborne-fraction.md) $\Delta C_A^{\mathrm{c}}/E$ above the uncoupled baseline $1/(1 + \beta)$.

## Depends on

- [Atmosphere–ocean–land total carbon changes only by external fluxes](../carbon-cycle-reservoirs/carbon-atmosphere-ocean-land.md)
- [Bounds and asymptotic airborne fraction under multi-reservoir impulse response](cumulative-emissions-and-airborne-fraction.md)

## Proof depends on

- [Atmosphere–ocean–land total carbon changes only by external fluxes](../carbon-cycle-reservoirs/carbon-atmosphere-ocean-land.md)

## Sources

- P. Friedlingstein et al., *Climate–carbon cycle feedback analysis: Results from the C4MIP model intercomparison*, J. Climate 19(14) (2006), 3337–3353, Section 2, [DOI:10.1175/JCLI3800.1](https://doi.org/10.1175/JCLI3800.1).
