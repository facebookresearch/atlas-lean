# Global Temperature change Potential (GTP) and GWP* step–pulse equivalence

Convolving a pulse's forcing with the climate's temperature impulse response gives the temperature change a horizon later, whose ratio to that of carbon dioxide is the global temperature change potential; a sustained step in a short-lived emission rate and a carbon-dioxide pulse of explicit size have horizon-mean forcings that agree for long horizons.

Measure all times ($t$, $H$, lifetimes) in years, so the heat capacity $C > 0$ is in $\mathrm{W\,yr\,m^{-2}\,K^{-1}}$ and $\lambda > 0$ in $\mathrm{W\,m^{-2}\,K^{-1}}$, with $\tau_c = C/\lambda$ in years. Let the climate respond to a continuous forcing through the one-box balance $C\,d\Delta T/dt = F(t) - \lambda\,\Delta T$ with $\Delta T(0) = 0$. Multiplying by the integrating factor $e^{t/\tau_c}/C$ gives $\frac{d}{dt}\bigl(e^{t/\tau_c}\Delta T\bigr) = e^{t/\tau_c}F(t)/C$, so $\Delta T(t) = \int_0^t R_T(t - s)F(s)\,ds$ with temperature impulse response $R_T(t) = C^{-1}e^{-t/\tau_c}$; for constant forcing this reduces to the [explicit relaxation solution](../../two-box-climate-response/scalar-relaxation.md). Use the notation $A_x$, $R_x$ and $\mathrm{AGWP}_x$ of the [global warming potential](global-warming-potential-and-absolute-gwp.md) page.

**Definition and closed form (GTP).** For a unit-mass pulse of species $x$ at $t = 0$, the absolute and relative global temperature change potentials at horizon $H > 0$ are

$$
\mathrm{AGTP}_x(H) = \int_0^H A_x R_x(t)\,R_T(H - t)\,dt, \qquad \mathrm{GTP}_x(H) = \frac{\mathrm{AGTP}_x(H)}{\mathrm{AGTP}_{\mathrm{CO_2}}(H)} .
$$

**Theorem.** Then $\mathrm{AGTP}_{\mathrm{CO_2}}(H) > 0$ for every $H > 0$ (the integrand is positive), so $\mathrm{GTP}_x(H)$ is well defined, and for a species with single lifetime $\tau_x > 0$, $R_x(t) = e^{-t/\tau_x}$,

$$
\mathrm{AGTP}_x(H) = \frac{A_x}{C}\,\frac{\tau_x\tau_c}{\tau_c - \tau_x}\Bigl(e^{-H/\tau_c} - e^{-H/\tau_x}\Bigr) \quad (\tau_x \ne \tau_c), \qquad \mathrm{AGTP}_x(H) = \frac{A_x}{C}\,H\,e^{-H/\tau_c} \quad (\tau_x = \tau_c).
$$

**Step–pulse comparison (GWP-star).** Let the emission rate of $x$ increase at $t = 0$ by a constant $\Delta E_x > 0$ (mass per unit time) and stay there. Its forcing is $A_x\tau_x\Delta E_x\bigl(1 - e^{-t/\tau_x}\bigr)$, which tends to the terminal value $F_\infty = A_x\tau_x\Delta E_x$; with $z = H/\tau_x$ its mean over $[0, H]$ is $F_\infty\bigl[1 - (1 - e^{-z})/z\bigr]$. Let a single carbon-dioxide pulse of mass $P^{\ast} = \mathrm{GWP}_x(H)\,H\,\Delta E_x$ be emitted at $t = 0$. Then the mean forcing of that pulse over $[0, H]$ is

$$
\frac{1}{H}\int_0^H A_{\mathrm{CO_2}}\,P^{\ast}\,R_{\mathrm{CO_2}}(t)\,dt = \Delta E_x\,\mathrm{AGWP}_x(H) = \bigl(1 - e^{-z}\bigr)F_\infty .
$$

So the GWP-star pulse matches $(1 - e^{-z})$ times the step's terminal forcing, not the step's mean forcing; the two means differ at finite $z$ (for $z = 1$ they are about $0.632\,F_\infty$ for the pulse and $0.368\,F_\infty$ for the step) and agree only asymptotically, both tending to $F_\infty$ as $z \to \infty$. The pulse whose mean forcing equals the step's mean exactly is

$$
P_{\mathrm{exact}} = \frac{H\,F_\infty}{\mathrm{AGWP}_{\mathrm{CO_2}}(H)}\left[1 - \frac{1 - e^{-z}}{z}\right].
$$

Neither statement equates the forcing or temperature histories. The comparison illustrates why Allen and co-authors treat a change in the emission rate of a short-lived pollutant, multiplied by $\mathrm{GWP}_x(H)\,H$, as a carbon-dioxide-equivalent emission, whereas multiplying the emission rate itself by $\mathrm{GWP}_x(H)$ misrepresents the warming of sustained short-lived emissions; their metric is defined from emission rates and is not this toy calculation.

Proof sketch: the GTP closed form is the elementary integral $\int_0^H e^{-H/\tau_c}e^{t(1/\tau_c - 1/\tau_x)}\,dt$. For the step, $\int_0^t A_x e^{-(t - s)/\tau_x}\Delta E_x\,ds = A_x\tau_x\Delta E_x(1 - e^{-t/\tau_x})$, whose mean over $[0, H]$ is $F_\infty\bigl(1 - (1 - e^{-z})/z\bigr)$. For the pulse, the mean forcing is $P^{\ast}\,\mathrm{AGWP}_{\mathrm{CO_2}}(H)/H = \Delta E_x\,\mathrm{GWP}_x(H)\,\mathrm{AGWP}_{\mathrm{CO_2}}(H) = \Delta E_x\,\mathrm{AGWP}_x(H)$, and $\mathrm{AGWP}_x(H) = A_x\tau_x(1 - e^{-H/\tau_x})$; solving $P\,\mathrm{AGWP}_{\mathrm{CO_2}}(H)/H$ equal to the step mean gives $P_{\mathrm{exact}}$.

Scope: the comparison concerns horizon-mean forcing, not the forcing path, and assumes constant radiative efficiencies and a linear carbon cycle; it neglects the slow adjustment of temperature to a sustained forcing, which later refinements of the metric account for.

## Depends on

- [Absolute Global Warming Potential (AGWP) and Global Warming Potential (GWP)](global-warming-potential-and-absolute-gwp.md)
- [Explicit relaxation solution of the one-box energy balance](../../two-box-climate-response/scalar-relaxation.md)

## Proof depends on

- [Absolute Global Warming Potential (AGWP) and Global Warming Potential (GWP)](global-warming-potential-and-absolute-gwp.md)

## Sources

- K. P. Shine, J. S. Fuglestvedt, K. Hailemariam, and N. Stuber, Alternatives to the Global Warming Potential for comparing climate impacts of emissions of greenhouse gases, Climatic Change 68 (2005), 281–302, [DOI:10.1007/s10584-005-1146-9](https://doi.org/10.1007/s10584-005-1146-9)
- M. R. Allen, K. P. Shine, J. S. Fuglestvedt, et al., A solution to the misrepresentations of CO2-equivalent emissions of short-lived climate pollutants under ambitious mitigation, npj Climate and Atmospheric Science 1 (2018), 16, [DOI:10.1038/s41612-018-0026-8](https://doi.org/10.1038/s41612-018-0026-8)
