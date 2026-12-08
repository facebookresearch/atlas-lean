# Delayed returns from finite immunity windows

This page concerns what a finite immunity window after recovery or after a vaccine dose does to the susceptible compartment in the time-since-immunization SIR model with several vaccines.

Let $S(t)$ and $I(t)$ be the susceptible and infected populations. Let $R(t,\tau)$ be the density of individuals at time $t$ who recovered at time $t - \tau$, for $\tau \in [0, T_R]$, and let $V_j(t,\tau)$ be the density of those dosed with vaccine $j$ at time $t - \tau$, for $\tau \in [0, T_j]$ and $j = 1,\dots,m$, where $m$ is the number of vaccines. Vaccine $j$ is administered at rate $p_j(t, S, V, I, R) \ge 0$, where $V = (V_1,\dots,V_m)$. The system is

$$\begin{aligned} \dot S &= -\rho_S\,I\,S + R(t,T_R) + \sum_{j=1}^m V_j(t,T_j) - \sum_{j=1}^m p_j,\\ \dot I &= \Bigl(\rho_S\,S + \int_0^{T_R}\rho_R(\tau)R(t,\tau)\,d\tau + \sum_{j=1}^m\int_0^{T_j}\rho_j(\tau)V_j(t,\tau)\,d\tau\Bigr)I - \theta I - \mu I,\\ \partial_tR + \partial_\tau R &= -\rho_R(\tau)\,R\,I, \qquad R(t,0) = \theta I,\\ \partial_tV_j + \partial_\tau V_j &= -\rho_j(\tau)\,V_j\,I, \qquad V_j(t,0) = p_j . \end{aligned}$$

Here $\rho_S$ is the infectivity for susceptibles, $\theta$ the recovery rate and $\mu$ the disease mortality. The functions $\rho_R(\tau)$ and $\rho_j(\tau)$ give the residual susceptibility at time $\tau$ after recovery or after a dose of vaccine $j$. Individuals return to $S$ when their immunity window ends ($\tau = T_R$ or $\tau = T_j$), so $T_R$ and $T_j$ are the lengths of the immunity windows after recovery and after a dose of vaccine $j$.

**Lemma.** Each finite $T_R$ or $T_j$ adds a delayed return flux into $S$.

## Expansion

Each immune compartment is a McKendrick-type transport equation in the time-since-immunization variable. Its inflow at $\tau = 0$ is the recovery or dosing rate, and its outflow at the end of the window feeds $S$.

## Sources

- Rinaldo M. Colombo, Mauro Garavello, "Infectious Diseases Spreading Fought by Multiple Vaccines Having a Prescribed Time Effect", arXiv (2021). Section 2 (return of recovered individuals to $S$ after time $T_R$), Section 3 (return of vaccinated individuals to $S$ at times $T_1$, $T_2$). <https://doi.org/10.48550/arXiv.2112.14626>. Published version: Acta Biotheoretica 71(1) (2023), article 1, <https://doi.org/10.1007/s10441-022-09452-4>; locators above refer to the arXiv version.
