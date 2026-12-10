# Quanta concentration in a well-mixed room

This page is about the airborne concentration of infectious quanta in a room. In the room, infectious occupants emit quanta at a constant rate, and ventilation, deposition and inactivation remove them. The question is how this concentration changes in time from a given initial value.

**Setting.** A room of volume $V > 0$ contains $I \ge 0$ infectious occupants, each emitting airborne infectious quanta at a constant rate $\mathrm{ER}_q \ge 0$ (quanta per hour). A *quantum* is the dose of airborne droplet nuclei that infects a susceptible with probability $1 - e^{-1} \approx 63\%$. Infectious quanta are removed by first-order processes at the total rate

$$\mathrm{IVRR} = \mathrm{AER} + k + \lambda > 0,$$

the sum of the air exchange rate $\mathrm{AER}$, the deposition rate $k$ and the viral inactivation rate $\lambda$. Assume the room is instantaneously and evenly mixed, the removal rate is constant, and the latent period is longer than the exposure, so that no new emitters appear. The quanta concentration $n(t)$ (quanta per cubic metre at time $t$) then solves the mass balance

$$\frac{dn}{dt} = \frac{\mathrm{ER}_q\, I}{V} - \mathrm{IVRR}\; n, \qquad n(0) = n_0 \ge 0 ,$$

where $n_0$ is the initial quanta concentration.

**Proposition.** For $t \ge 0$,
$$n(t) = n_0\, e^{-\mathrm{IVRR}\, t} + \frac{\mathrm{ER}_q\, I}{\mathrm{IVRR}\; V}\left(1 - e^{-\mathrm{IVRR}\, t}\right),$$
which increases (or decreases) monotonically to the steady state $n_\infty = \mathrm{ER}_q I / (\mathrm{IVRR}\, V)$.

## Expansion

The mass balance is linear with constant coefficients, so the formula is the variation-of-constants solution. The model ignores size-dependent settling (a single $k$ is used) and spatial gradients near the emitter.

## Sources

- G. Buonanno, L. Morawska, L. Stabile, "Quantitative assessment of the risk of airborne transmission of SARS-CoV-2 infection: Prospective and retrospective applications", Environment International 145 (2020) 106112, Section 2.1.2, Eq. (2), <https://doi.org/10.1016/j.envint.2020.106112> (PMC7474922).
- L. Gammaitoni, M. C. Nucci, "Using a mathematical model to evaluate the efficacy of TB control measures", Emerging Infectious Diseases 3 (1997) 335–342, <https://doi.org/10.3201/eid0303.970310>.
