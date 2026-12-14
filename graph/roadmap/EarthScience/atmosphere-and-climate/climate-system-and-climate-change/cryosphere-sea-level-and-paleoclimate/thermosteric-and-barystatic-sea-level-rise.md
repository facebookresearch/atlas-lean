# Thermosteric, halosteric, and barystatic sea-level change

At fixed column mass, a change in seawater density changes local sea level by the vertical integral of thermal expansion minus haline contraction; adding land water mass above flotation instead raises global-mean sea level by its freshwater volume divided by ocean area.

**Steric change.** Consider a water column of fixed horizontal cross-section over a fixed sea floor at $z = -D$, with free surface at $z = \eta$, in hydrostatic balance under constant gravity $g > 0$ and constant surface pressure. Let its density be $\rho(z) > 0$ and its mass per unit area $m = \int_{-D}^{\eta}\rho\,dz$. Label fluid layers by the overlying mass $m' \in [0, m]$, equivalently by pressure, and let $\Delta T$ and $\Delta S$ be the temperature and salinity changes of each mass layer. Assume a linear equation of state about a reference state $(T_0, S_0, \rho_0)$ at each pressure, with thermal expansion coefficient $\alpha_T$ and haline contraction coefficient $\beta_S$ depending on pressure: $\Delta\rho = \rho_0\bigl(-\alpha_T\Delta T + \beta_S\Delta S\bigr)$.

**Theorem.** If the column mass $m$ is unchanged (no net mass flux into the column), then, to first order in $(\Delta T, \Delta S)$,

$$
\Delta\eta_{\mathrm{steric}} = -\int_{-D}^{\eta}\frac{\Delta\rho}{\rho}\,dz = \int_{-D}^{\eta}\frac{\rho_0}{\rho}\bigl(\alpha_T\,\Delta T - \beta_S\,\Delta S\bigr)\,dz,
$$

which splits into a thermosteric part (the $\alpha_T$ term) and a halosteric part (the $\beta_S$ term). Approximating $\rho_0/\rho$ by $1$ (seawater density varies by a few percent) gives $\Delta\eta_{\mathrm{steric}} = \int_{-D}^{\eta}\bigl(\alpha_T\Delta T - \beta_S\Delta S\bigr)\,dz$. If $\alpha_T$, the specific heat $c_p > 0$ and $\rho_0$ are uniform and the ocean footprint has fixed area $A_o > 0$, the global-mean thermosteric rise is $\alpha_T\,\Delta\mathrm{OHC}/(\rho_0 c_p A_o)$ (a constant-coefficient specialization of the global-mean thermosteric integral), where $\Delta\mathrm{OHC} = \int\rho_0 c_p\Delta T\,dV$ is the change in ocean heat content.

**Barystatic change.** Let $\Delta M_{\mathrm{af}}$ be the change in the mass of water added to the ocean from land: water formerly stored as land ice or land water, counting only ice above flotation, so excluding floating ice and the part of grounded marine ice whose liquid-water volume equals the seawater it already displaces. If this water enters an ocean of fixed area $A_o > 0$, with its volume converted at the freshwater density $\rho_w > 0$ and the volume change on mixing neglected, the global-mean barystatic sea-level change is

$$
\Delta\eta_{\mathrm{bary}} = \frac{\Delta M_{\mathrm{af}}}{\rho_w A_o}.
$$

For ice grounded entirely above sea level whose melt all reaches the ocean, $\Delta M_{\mathrm{af}} = -\Delta M_{\mathrm{ice}}$, minus the change in ice mass.

Proof sketch: in mass coordinates the column height is $\eta + D = \int_0^m \rho^{-1}\,dm'$, so at fixed mass $\Delta\eta = \int_0^m \Delta(\rho^{-1})\,dm'$ exactly, with each mass layer keeping its label. Since $\Delta(\rho^{-1}) = -\Delta\rho/\rho^2 + O(\Delta\rho^2)$ and $dm' = \rho\,dz$, the first-order formula follows. The heat-content form integrates $\alpha_T\Delta T$ over the ocean volume and divides by $A_o$. For the barystatic term, the added volume is $\Delta M_{\mathrm{af}}/\rho_w$ spread over $A_o$; water below flotation already occupies ocean volume and adds none.

Scope: changes at fixed depth in an Eulerian frame need not equal the changes of mass layers used here. Halosteric terms can be large locally; with uniform coefficients and salt conserved in a fixed ocean mass, their global-mean first-order contribution cancels, and its actual smallness is empirical, since equal and opposite salinity changes in layers with different $\beta_S$ need not cancel. $A_o$ is held fixed (no shoreline migration), and regional patterns from gravitational, rotational and solid-Earth responses to mass redistribution are not included: the barystatic formula is a global mean only. Gregory and co-authors give these definitions as steric sea-level change (their Eqs. 26–31), global-mean thermosteric rise (Eq. 32) and barystatic sea-level rise with freshwater density and the above-flotation convention (Eq. 37 and the text before it), and explain why the global-mean halosteric change is practically zero.

## Depends on

None.

## Proof depends on

None.

## Sources

- J. M. Gregory, S. M. Griffies, C. W. Hughes, et al., Concepts and Terminology for Sea Level: Mean, Variability and Change, Both Local and Global, Surv. Geophys. 40 (2019), 1251–1289, Section 5, Eqs. (26)–(32) and (37), [DOI:10.1007/s10712-019-09525-z](https://doi.org/10.1007/s10712-019-09525-z)
