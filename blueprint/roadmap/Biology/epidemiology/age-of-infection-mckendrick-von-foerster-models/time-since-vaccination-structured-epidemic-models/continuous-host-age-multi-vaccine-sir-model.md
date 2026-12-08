# Continuous-host-age multi-vaccine SIR model

This page describes how the time-since-immunization SIR model with several vaccines is given a continuous host age, so that infection, immunity, recovery, mortality and dosing can differ between ages while individuals grow older in time.

Without age structure, let $S(t)$ and $I(t)$ be the susceptible and infected populations, let $R(t,\tau)$ be the density of individuals at time $t$ who recovered at time $t - \tau$, for $\tau \in [0, T_R]$, and let $V_j(t,\tau)$ be the density of those dosed with vaccine $j$ at time $t - \tau$, for $\tau \in [0, T_j]$ and $j = 1,\dots,m$, where $m$ is the number of vaccines. Vaccine $j$ is administered at rate $p_j(t, S, V, I, R) \ge 0$ (the dosing control), where $V = (V_1,\dots,V_m)$. The framework is the model

$$\begin{aligned} \dot S &= -\rho_S\,I\,S + R(t,T_R) + \sum_{j=1}^m V_j(t,T_j) - \sum_{j=1}^m p_j,\\ \dot I &= \Bigl(\rho_S\,S + \int_0^{T_R}\rho_R(\tau)R(t,\tau)\,d\tau + \sum_{j=1}^m\int_0^{T_j}\rho_j(\tau)V_j(t,\tau)\,d\tau\Bigr)I - \theta I - \mu I,\\ \partial_tR + \partial_\tau R &= -\rho_R(\tau)\,R\,I, \qquad R(t,0) = \theta I,\\ \partial_tV_j + \partial_\tau V_j &= -\rho_j(\tau)\,V_j\,I, \qquad V_j(t,0) = p_j , \end{aligned}$$

where $\rho_S$ is the infectivity for susceptibles, $\theta$ the recovery rate, $\mu$ the disease mortality, and $\rho_R(\tau)$, $\rho_j(\tau)$ the residual susceptibilities at time $\tau$ after recovery or after a dose of vaccine $j$. Individuals return to $S$ when their immunity window ends ($\tau = T_R$ or $\tau = T_j$).

With a host age $a \ge 0$, the unknowns become $S(t,a)$, $I(t,a)$, $R(t,a,\tau)$ for $\tau \in [0, T_R(a)]$ and $V_j(t,a,\tau)$ for $\tau \in [0, T_j(a)]$: the densities at time $t$ of individuals of age $a$ in each compartment. The rates $\rho_S(a)$, $\theta(a)$, $\mu(a)$, $\rho_R(a,\tau)$, $\rho_j(a,\tau)$, the immunity windows $T_R(a)$, $T_j(a)$ and the dosing controls $p_j(t,a,S,V,I,R)$ are those for individuals of age $a$. The ageing transport term $\partial_a$ is the derivative with respect to $a$ of the unknown in each equation, and it describes the ageing of individuals. The function $b(t)$ is the natality at time $t$. The source writes this system out for a single vaccine and calls the case of several vaccines only technically more intricate.

**Definition.** The framework extends to a continuous host age $a$, a real variable $a \ge 0$, by letting all rates, immunity windows $T_R(a)$, $T_j(a)$ and dosing controls depend on $a$, with ageing transport $\partial_a$ added to every equation:
$$\begin{aligned} \partial_tS + \partial_aS &= -\rho_S\,I\,S + R(t,a,T_R(a)) + \sum_{j=1}^m V_j(t,a,T_j(a)) - \sum_{j=1}^m p_j,\\ \partial_tI + \partial_aI &= \Bigl(\rho_S\,S + \int_0^{T_R(a)}\rho_R(a,\tau)R(t,a,\tau)\,d\tau + \sum_{j=1}^m\int_0^{T_j(a)}\rho_j(a,\tau)V_j(t,a,\tau)\,d\tau\Bigr)I - \theta I - \mu I,\\ \partial_tR + \partial_aR + \partial_\tau R &= -\rho_R(a,\tau)\,R\,I, \qquad R(t,a,0) = \theta I,\\ \partial_tV_j + \partial_aV_j + \partial_\tau V_j &= -\rho_j(a,\tau)\,V_j\,I, \qquad V_j(t,a,0) = p_j , \end{aligned}$$
with the newborn boundary conditions $S(t,0) = b(t)$, $I(t,0) = 0$, $R(t,0,\tau) = 0$ and $V_j(t,0,\tau) = 0$.

## Sources

- Rinaldo M. Colombo, Mauro Garavello, "Infectious Diseases Spreading Fought by Multiple Vaccines Having a Prescribed Time Effect", arXiv (2021). Section 4 (continuous age structure). <https://doi.org/10.48550/arXiv.2112.14626>. Published version: Acta Biotheoretica 71(1) (2023), article 1, <https://doi.org/10.1007/s10441-022-09452-4>; locators above refer to the arXiv version.
