# Threshold dynamics of a three-stage HIV model

This page asks how the long-time behaviour of a three-stage HIV transmission model depends on its basic reproduction number. In the model, infected individuals are structured by the time spent in their current stage. The question is when the infection dies out, when the endemic state is stable, and when the infection persists.

**Model.** Susceptibles $S(t)$ are recruited at rate $\Lambda$ and die at rate $\mu$. Infected individuals pass through three successive HIV stages, $j=1$ (primary infection), $j=2$ (asymptomatic latency) and $j=3$ (AIDS), with densities $i_j(t,a)$ structured by the time $a$ spent in the current stage:

$$\begin{cases}
\dot S=\Lambda-\mu S-\dfrac SP\displaystyle\int_0^\infty\beta(a)\big(i_1+\varepsilon i_2+\delta i_3\big)(t,a)\,da,\\[4pt]
i_1(t,0)=\dfrac SP\displaystyle\int_0^\infty\beta(a)\big(i_1+\varepsilon i_2+\delta i_3\big)(t,a)\,da,\quad (\partial_t+\partial_a)i_1=-(\gamma_1+d_1)i_1,\\[4pt]
i_2(t,0)=\displaystyle\int_0^\infty\gamma_1i_1\,da,\quad(\partial_t+\partial_a)i_2=-(\gamma_2+d_2)i_2,\\[4pt]
i_3(t,0)=\displaystyle\int_0^\infty\gamma_2i_2\,da,\quad(\partial_t+\partial_a)i_3=-d_3i_3,
\end{cases}$$

with frequency-dependent incidence through the total population $P=S+\int_0^\infty(i_1+i_2+i_3)\,da$ and initial data $S(0)=S_0$, $i_j(0,a)=i_{j0}(a)$ for $j=1,2,3$. Here $\beta(a)$ is stage-age-dependent infectivity. The factors $\varepsilon>0$ and $\delta\ge0$ scale infectivity in stages 2 and 3. The functions $\gamma_1(a)$ and $\gamma_2(a)$ are the rates of progression from stage 1 to stage 2 and from stage 2 to stage 3, and $d_1,d_2,d_3$ are the death rates in the three stages. The parameters satisfy the following conditions: $\Lambda,\mu>0$; $\beta,d_1,d_2,d_3,\gamma_1,\gamma_2$ are non-negative, essentially bounded functions on $(0,\infty)$ with $d_j\ge\mu$; $\beta$ and $\gamma_j$ are Lipschitz continuous almost everywhere; and for every $a>0$ there are ages beyond $a$ near which $\beta$, respectively $\gamma_j$, is positive. The semiflow is the solution map of the model, which sends initial data $(S_0,i_{10},i_{20},i_{30})$ to the state at time $t$; see [Global attractor of a three-stage HIV model](global-attractor-of-a-three-stage-hiv-model.md). Let $D_j(a)=\exp\!\big(-\int_0^a(\gamma_j+d_j)\big)$ for $j=1,2$ and $D_3(a)=\exp\!\big(-\int_0^ad_3\big)$, and set $\Omega_j=\int_0^\infty\beta D_j$ and $\Gamma_j=\int_0^\infty\gamma_jD_j$. $E^0=(\Lambda/\mu,0,0,0)$ is the disease-free equilibrium. When $\mathcal R_0>1$, $E^*$ is the unique endemic equilibrium, the time-independent solution with non-zero infected densities; see [Equilibria of a three-stage HIV model](equilibria-of-a-three-stage-hiv-model.md).

**Theorem.** With

$$\mathcal R_0=\Omega_1+\varepsilon\,\Omega_2\Gamma_1+\delta\,\Omega_3\Gamma_1\Gamma_2,$$

$E^0$ is globally asymptotically stable if $\mathcal R_0<1$ and unstable if $\mathcal R_0>1$. If $\mathcal R_0>1$, $E^*$ is locally asymptotically stable, and solutions with $i_{10}=i_{20}=i_{30}=0$ tend to $E^0$. The semiflow is also uniformly persistent, i.e. there is $\nu>0$ with $\liminf_{t\to\infty}\int_0^\infty\beta(a)\big(i_1+\varepsilon i_2+\delta i_3\big)(t,a)\,da\ge\nu$, for every initial condition with $i_{10}+i_{20}\ne0$, and, when $\delta>0$, for every initial condition with $i_{10}+i_{20}+i_{30}\ne0$.

The persistence clause applies only to these initial data. Take $\delta=0$, $i_{10}=i_{20}=0$ and $i_{30}\ne0$. Then the inflows $i_1(t,0)=\frac SP\int\beta(0+0+0)\,da=0$ and $i_2(t,0)=\int\gamma_1i_1\,da=0$ vanish for all $t$, while $i_3$ decays since $d_3\ge\mu>0$. The force of infection is identically zero and nothing persists, even when $\mathcal R_0=\Omega_1+\varepsilon\Omega_2\Gamma_1>1$. When $\delta>0$, stage-3 individuals themselves transmit.

## Expansion

Write $E_j(t)=i_j(t,0)$ for the boundary fluxes. Along characteristics the stage densities are explicit, $i_j(t,a)=E_j(t-a)D_j(a)$ for $t\ge a$, so the model reduces to Volterra equations for the $E_j$. Global stability of $E^0$ follows from a comparison argument on these equations. Persistence follows from uniform weak persistence combined with the existence of the attractor.

## Sources

- Mboya Ba, Ramsès Djidjou-Demasse, Mountaga Lam, Jean-Jules Tewa, "Optimal intervention strategies of staged progression HIV infections through an age-structured model with probabilities of ART drop out", arXiv:1911.06703 (2019), Theorem 2.3, <https://doi.org/10.48550/arXiv.1911.06703>.
