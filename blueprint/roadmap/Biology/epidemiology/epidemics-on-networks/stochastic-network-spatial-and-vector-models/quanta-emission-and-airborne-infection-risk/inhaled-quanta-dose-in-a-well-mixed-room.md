# Inhaled quanta dose in a well-mixed room

This page is about the dose of infectious quanta that a susceptible person inhales during a finite exposure in a well-mixed room with infectious emitters. It answers how this dose depends on the exposure time, the inhalation rate and the initial and steady-state quanta concentrations.

**Setting.** A room of volume $V > 0$ contains $I \ge 0$ infectious occupants, each emitting airborne infectious quanta at a constant rate $\mathrm{ER}_q \ge 0$ (quanta per hour). A *quantum* is the dose of airborne droplet nuclei that infects a susceptible with probability $1 - e^{-1} \approx 63\%$. Infectious quanta are removed by first-order processes at the total rate $\mathrm{IVRR} = \mathrm{AER} + k + \lambda > 0$, the sum of the air exchange rate $\mathrm{AER}$, the deposition rate $k$ and the viral inactivation rate $\lambda$. Assume the room is instantaneously and evenly mixed, the removal rate is constant, and the latent period is longer than the exposure, so that no new emitters appear. The quanta concentration $n(t)$ (quanta per cubic metre at time $t$) then solves the mass balance

$$\frac{dn}{dt} = \frac{\mathrm{ER}_q\, I}{V} - \mathrm{IVRR}\; n, \qquad n(0) = n_0 \ge 0 ,$$

where $n_0$ is the initial quanta concentration. Write $n_\infty = \mathrm{ER}_q I / (\mathrm{IVRR}\, V)$ for the steady-state concentration. The inhalation rate $\mathrm{IR}$ is the volume of air that the susceptible inhales per hour, $T$ is the exposure time, and $D_q$ is the dose of quanta received.

**Proposition.** A susceptible inhaling at constant rate $\mathrm{IR}$ for a time $T$ receives the dose
$$D_q = \mathrm{IR}\int_0^T n(t)\, dt = \mathrm{IR}\left[\, n_\infty T + (n_0 - n_\infty)\,\frac{1 - e^{-\mathrm{IVRR}\, T}}{\mathrm{IVRR}} \right].$$

## Expansion

The concentration is $n(t) = n_0\, e^{-\mathrm{IVRR}\, t} + n_\infty\left(1 - e^{-\mathrm{IVRR}\, t}\right)$ (see [Quanta concentration in a well-mixed room](quanta-concentration-in-a-well-mixed-room.md)). Integrating it term by term gives the dose, because $\int_0^T e^{-\mathrm{IVRR}\,t}dt = (1 - e^{-\mathrm{IVRR}\,T})/\mathrm{IVRR}$. When $n_0 = n_\infty$ or $T \gg 1/\mathrm{IVRR}$, the transient term vanishes and the dose reduces to the steady-state dose $\mathrm{IR}\, n_\infty T$. For short exposures in a room that starts clean, the transient term makes the dose smaller than the steady-state dose.

## Sources

- G. Buonanno, L. Morawska, L. Stabile, "Quantitative assessment of the risk of airborne transmission of SARS-CoV-2 infection: Prospective and retrospective applications", Environment International 145 (2020) 106112, Section 2.1.3, Eq. (3), <https://doi.org/10.1016/j.envint.2020.106112> (PMC7474922).
