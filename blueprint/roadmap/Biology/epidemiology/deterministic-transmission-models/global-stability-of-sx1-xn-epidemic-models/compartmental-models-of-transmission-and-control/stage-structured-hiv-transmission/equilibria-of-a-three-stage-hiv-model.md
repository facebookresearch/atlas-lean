# Equilibria of a three-stage HIV model

This page describes the steady states of a three-stage HIV transmission model with frequency-dependent incidence, in which infected individuals are structured by the time spent in their current stage. It asks how the number of steady states depends on the basic reproduction number.

**Model.** Susceptibles $S(t)$ are recruited at rate $\Lambda$ and die at rate $\mu$. Infected individuals pass through three successive HIV stages, $j=1$ (primary infection), $j=2$ (asymptomatic latency) and $j=3$ (AIDS), with densities $i_j(t,a)$ structured by the time $a$ spent in the current stage:

$$\begin{cases}
\dot S=\Lambda-\mu S-\dfrac SP\displaystyle\int_0^\infty\beta(a)\big(i_1+\varepsilon i_2+\delta i_3\big)(t,a)\,da,\\[4pt]
i_1(t,0)=\dfrac SP\displaystyle\int_0^\infty\beta(a)\big(i_1+\varepsilon i_2+\delta i_3\big)(t,a)\,da,\quad (\partial_t+\partial_a)i_1=-(\gamma_1+d_1)i_1,\\[4pt]
i_2(t,0)=\displaystyle\int_0^\infty\gamma_1i_1\,da,\quad(\partial_t+\partial_a)i_2=-(\gamma_2+d_2)i_2,\\[4pt]
i_3(t,0)=\displaystyle\int_0^\infty\gamma_2i_2\,da,\quad(\partial_t+\partial_a)i_3=-d_3i_3,
\end{cases}$$

with frequency-dependent incidence through the total population $P=S+\int_0^\infty(i_1+i_2+i_3)\,da$. Here $\beta(a)$ is stage-age-dependent infectivity. The factors $\varepsilon>0$ and $\delta\ge0$ scale infectivity in stages 2 and 3. The functions $\gamma_1(a)$ and $\gamma_2(a)$ are the rates of progression from stage 1 to stage 2 and from stage 2 to stage 3, and $d_1,d_2,d_3$ are the death rates in the three stages. The parameters satisfy the following conditions: $\Lambda,\mu>0$; $\beta,d_1,d_2,d_3,\gamma_1,\gamma_2$ are non-negative, essentially bounded functions on $(0,\infty)$ with $d_j\ge\mu$; $\beta$ and $\gamma_j$ are Lipschitz continuous almost everywhere; and for every $a>0$ there are ages beyond $a$ near which $\beta$, respectively $\gamma_j$, is positive. Let $D_j(a)=\exp\!\big(-\int_0^a(\gamma_j+d_j)\big)$ for $j=1,2$ and $D_3(a)=\exp\!\big(-\int_0^ad_3\big)$, and set $\Omega_j=\int_0^\infty\beta D_j$ and $\Gamma_j=\int_0^\infty\gamma_jD_j$. An equilibrium is a solution that does not depend on $t$. The disease-free equilibrium has all infected densities equal to zero, and an endemic equilibrium has non-zero infected densities.

**Proposition.** With

$$\mathcal R_0=\Omega_1+\varepsilon\,\Omega_2\Gamma_1+\delta\,\Omega_3\Gamma_1\Gamma_2,$$

if $\mathcal R_0\le1$ the disease-free equilibrium $E^0=(\Lambda/\mu,0,0,0)$ is the only equilibrium; if $\mathcal R_0>1$ there is also a unique endemic equilibrium $E^*$.

## Expansion

$\Gamma_1$ and $\Gamma_2$ are the probabilities of surviving stage 1 and stage 2 and progressing to the next stage. $\Omega_j$ is the expected number of infections caused while in stage $j$ by one individual entering it in a fully susceptible population. $\mathcal R_0$ therefore sums the secondary infections produced along the progression path, primary $\to$ latency $\to$ AIDS, weighted by the probability of reaching each stage.

## Sources

- Mboya Ba, Ramsès Djidjou-Demasse, Mountaga Lam, Jean-Jules Tewa, "Optimal intervention strategies of staged progression HIV infections through an age-structured model with probabilities of ART drop out", arXiv:1911.06703 (2019), Proposition 2.2, <https://doi.org/10.48550/arXiv.1911.06703>.
