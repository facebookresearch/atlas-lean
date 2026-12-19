# Two-box Brewer–Dobson transport model of tropical and extratropical column ozone

The two-box Brewer–Dobson transport model describes the mean ozone columns of a tropical and an extratropical region that relax toward photochemical-equilibrium columns while the residual circulation carries tropical ozone poleward at frequency $k_t \ge 0$, weighted by the area ratio of the two regions.

**Definition.** Let $A_T > 0$ and $A_E > 0$ be the areas of a tropical and an extratropical region, $\alpha = A_T/A_E$, and let $\Omega_T^{*}, \Omega_E^{*} > 0$ be photochemical-equilibrium ozone columns with photochemical relaxation times $\tau_T, \tau_E > 0$. The *two-box Brewer–Dobson transport model* with transport frequency $k_t \ge 0$ is the linear system

$$
\frac{d\Omega_T}{dt} = \frac{\Omega_T^{*} - \Omega_T}{\tau_T} - k_t\Omega_T, \qquad \frac{d\Omega_E}{dt} = \frac{\Omega_E^{*} - \Omega_E}{\tau_E} + \alpha k_t\Omega_T,
$$

for the mean columns $\Omega_T(t), \Omega_E(t)$ of the two regions. The term $-k_t\Omega_T$ is one-way export of tropical ozone by the residual circulation, which lifts tropical air and carries it poleward and downward, and $\alpha k_t\Omega_T$ is the same mass flux spread over the extratropical area; photochemistry enters only as linear relaxation toward the equilibrium columns.

This is a reduced illustrative model, not an exact discretization of the zonal-mean odd-oxygen continuity equation: it transports ozone columns directly, ignores the return flow and two-way mixing, and closes photochemistry linearly.

**Context.** With stocks $A_T\Omega_T$ and $A_E\Omega_E$, the transport terms are an internal transfer between two compartments, so by the [total-stock balance](../../box-models-with-internal-transfers/has-deriv-at-total-stock.md) they leave the area-weighted total $A_T\Omega_T + A_E\Omega_E$ unchanged; only photochemistry changes it. Setting both derivatives to zero gives the steady columns $\Omega_T^{\mathrm{ss}} = \Omega_T^{*}/(1 + k_t\tau_T)$ and $\Omega_E^{\mathrm{ss}} = \Omega_E^{*} + \alpha k_t\tau_E\Omega_T^{\mathrm{ss}}$, so for $k_t > 0$ transport lowers the tropical column below its photochemical value and raises the extratropical one above its own. The tropical equation is a scalar relaxation at rate $1/\tau_T + k_t$, and the extratropical deviation is driven by it through the forcing $\alpha k_t(\Omega_T(t) - \Omega_T^{\mathrm{ss}})$, which [Duhamel's formula](../../../../Analysis/ordinary-differential-equations/duhamel-variation-of-constants.md) with operator $-1/\tau_E$ resolves; both deviations decay.

The observed pattern the model illustrates rests on the cited sources: column ozone is generally lowest in the tropics and highest at middle to high latitudes in late winter and spring, where ozone carried by the residual circulation accumulates in a lower stratosphere with long photochemical lifetimes. There are exceptions the toy model cannot capture, most prominently the Antarctic ozone hole in spring.

## Depends on

- [Atmospheric mixing ratio, column density, and Dobson unit](../atmospheric-composition-and-lifetimes/mixing-ratio-number-density-and-dobson-column-abundance.md)

## Proof depends on

None.

## Sources

- N. Butchart, The Brewer–Dobson circulation, Rev. Geophys. 52 (2014), 157–184, [DOI:10.1002/2013RG000448](https://doi.org/10.1002/2013RG000448)
- J. H. Seinfeld and S. N. Pandis, Atmospheric Chemistry and Physics, 3rd ed., Wiley (2016), Section 5.9
