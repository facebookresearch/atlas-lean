# Exponential dose-response model for quanta

This page is about the probability that a susceptible person becomes infected after inhaling airborne infectious quanta. It answers how this probability depends on the inhaled dose of quanta when quanta are randomly distributed in the inhaled air.

**Setting.** A *quantum* is the dose of airborne droplet nuclei that infects a susceptible with probability $1 - e^{-1} \approx 63\%$. A susceptible inhales air that contains infectious quanta. The dose $D_q \ge 0$ is the mean number of quanta that the susceptible inhales during the exposure. $P_I$ is the probability that the susceptible becomes infected.

**Proposition.** If quanta are Poisson-distributed in the inhaled air, the probability of infection is
$$P_I = 1 - e^{-D_q}.$$

## Expansion

If the number of quanta inhaled is Poisson with mean $D_q$ and each quantum independently suffices to infect, infection fails only when zero quanta are inhaled, which has probability $e^{-D_q}$. One quantum on average gives $1 - e^{-1}$, which is the definition of a quantum. In a well-mixed room at steady state, with $I$ emitters each emitting $\mathrm{ER}_q$ quanta per hour, inhalation rate $\mathrm{IR}$, exposure time $T$, room volume $V$ and removal rate $\mathrm{IVRR}$, the dose is $\mathrm{IR}\,\mathrm{ER}_q\, I\, T/Q$ with $Q = \mathrm{IVRR}\cdot V$. The law then becomes the steady-state Wells–Riley formula $P_I = 1 - \exp(-\mathrm{IR}\,\mathrm{ER}_q\, I\, T/Q)$. The model ignores host heterogeneity in susceptibility, which would replace the exponential law by a beta-Poisson law.

## Sources

- G. Buonanno, L. Morawska, L. Stabile, "Quantitative assessment of the risk of airborne transmission of SARS-CoV-2 infection: Prospective and retrospective applications", Environment International 145 (2020) 106112, Section 2.1.4, Eq. (4), <https://doi.org/10.1016/j.envint.2020.106112> (PMC7474922).
- L. Gammaitoni, M. C. Nucci, "Using a mathematical model to evaluate the efficacy of TB control measures", Emerging Infectious Diseases 3 (1997) 335–342, <https://doi.org/10.3201/eid0303.970310>.
- E. C. Riley, G. Murphy, R. L. Riley, "Airborne spread of measles in a suburban elementary school", American Journal of Epidemiology 107 (1978) 421–432, <https://doi.org/10.1093/oxfordjournals.aje.a112560>.
