# Reproduction number of a three-stage age-since-infection HIV model

**Model.** Susceptibles $S(t)$ are recruited at rate $\Lambda$ and die at rate $\mu$. Infected individuals pass through three successive HIV stages, $j=1$ (primary infection), $j=2$ (asymptomatic latency) and $j=3$ (AIDS), with densities $i_j(t,a)$ structured by the time $a$ spent in the current stage:

$$\begin{cases}
\dot S=\Lambda-\mu S-\dfrac SP\displaystyle\int_0^\infty\beta(a)\big(i_1+\varepsilon i_2+\delta i_3\big)(t,a)\,da,\\[4pt]
i_1(t,0)=\dfrac SP\displaystyle\int_0^\infty\beta(a)\big(i_1+\varepsilon i_2+\delta i_3\big)(t,a)\,da,\quad (\partial_t+\partial_a)i_1=-(\gamma_1+d_1)i_1,\\[4pt]
i_2(t,0)=\displaystyle\int_0^\infty\gamma_1i_1\,da,\quad(\partial_t+\partial_a)i_2=-(\gamma_2+d_2)i_2,\\[4pt]
i_3(t,0)=\displaystyle\int_0^\infty\gamma_2i_2\,da,\quad(\partial_t+\partial_a)i_3=-d_3i_3,
\end{cases}$$

with frequency-dependent incidence through $P=S+\int(i_1+i_2+i_3)\,da$. Here $\beta(a)$ is stage-age-dependent infectivity, the factors $\varepsilon>0$ and $\delta\ge0$ scale infectivity in stages 2 and 3 (the source's model fixes these signs; with $\varepsilon<0$ the inflow $i_1(t,0)$ could be negative and solutions would leave the non-negative states), $\gamma_j(a)$ are progression rates, and $d_j$ are death rates. As in the source's Assumption 1.1: $\Lambda,\mu>0$; $\beta,d_1,d_2,d_3,\gamma_1,\gamma_2\in L^\infty_+(0,\infty)$ with $d_j\ge\mu$; $\beta$ and $\gamma_j$ are Lipschitz continuous almost everywhere; and for every $a>0$ there are ages beyond $a$ near which $\beta$, respectively $\gamma_j$, is positive. Let $D_j(a)=\exp\!\big(-\int_0^a(\gamma_j+d_j)\big)$ for $j=1,2$ and $D_3(a)=\exp\!\big(-\int_0^ad_3\big)$, and set $\Omega_j=\int_0^\infty\beta D_j$ and $\Gamma_j=\int_0^\infty\gamma_jD_j$.

**Theorem.** The model generates a unique strongly continuous, bounded dissipative and asymptotically smooth semiflow with a compact global attractor. With

$$\mathcal R_0=\Omega_1+\varepsilon\,\Omega_2\Gamma_1+\delta\,\Omega_3\Gamma_1\Gamma_2,$$

1. if $\mathcal R_0\le1$ the disease-free equilibrium $E^0=(\Lambda/\mu,0,0,0)$ is the only equilibrium; if $\mathcal R_0>1$ there is also a unique endemic equilibrium $E^*$;
2. $E^0$ is globally asymptotically stable if $\mathcal R_0<1$ and unstable if $\mathcal R_0>1$;
3. if $\mathcal R_0>1$, $E^*$ is locally asymptotically stable; solutions with $i_{10}=i_{20}=i_{30}=0$ tend to $E^0$; and the semiflow is uniformly persistent, i.e. there is $\nu>0$ with $\liminf_{t\to\infty}\int_0^\infty\beta(a)\big(i_1+\varepsilon i_2+\delta i_3\big)(t,a)\,da\ge\nu$, for every initial condition with $i_{10}+i_{20}\ne0$, and, when $\delta>0$, for every initial condition with $i_{10}+i_{20}+i_{30}\ne0$.

The source's Theorem 2.3(iii) prints the persistence clause for all initial conditions with "$i_{10}+i_{20}+i_{30}>0$". That is false when $\delta=0$, which its model allows: with $\delta=0$, $i_{10}=i_{20}=0$ and $i_{30}\ne0$, the inflows $i_1(t,0)=\frac SP\int\beta(0+0+0)\,da=0$ and $i_2(t,0)=\int\gamma_1i_1\,da=0$ vanish for all $t$, while $i_3$ decays since $d_3\ge\mu>0$; the force of infection is identically zero and nothing persists, even when $\mathcal R_0=\Omega_1+\varepsilon\Omega_2\Gamma_1>1$. The page therefore states the clause only for initial data with $i_{10}+i_{20}\ne0$, or with $i_{30}\ne0$ when $\delta>0$, where stage-3 individuals themselves transmit.

**Optimal ART control (the source's Section 4).** Treatment splits stages $1$ and $2$ into untreated classes $i_j$, treatment-failure or drop-out classes $i_{j,TF}$ and treatment-success classes $i_{j,TS}$ ($j=1,2$); drop-outs progress at rates $\gamma_{1,TF}(a)$, $\gamma_{2,TF}(a)$. The controls $h=(h_1,h_2,h_{2,TF})$ are the proportions put on ART at stage 1, at stage 2 among those untreated at stage 1, and at stage 2 among stage-1 drop-outs, and $p_1,p_2,p_{2,TF}\in[0,1]$ are the corresponding drop-out probabilities. With $E_1=\int_0^\infty\beta\,[i_1+i_{1,TF}+\varepsilon(i_2+i_{2,TF})+\delta i_3]\,da$, $E_2=\int_0^\infty\gamma_1i_1\,da$, $E_{2,TF}=\int_0^\infty\gamma_{1,TF}i_{1,TF}\,da$, $E_3=\int_0^\infty(\gamma_2i_2+\gamma_{2,TF}i_{2,TF})\,da$ and $P$ the total population, the controlled system is

$$\begin{aligned}&\dot S=\Lambda-\mu S-SE_1/P,\qquad (\partial_t+\partial_a)i_1=-(\gamma_1+d_1)i_1,\quad (\partial_t+\partial_a)i_{1,TF}=-(\gamma_{1,TF}+d_1)i_{1,TF},\quad (\partial_t+\partial_a)i_{1,TS}=-d_1i_{1,TS},\\&(\partial_t+\partial_a)i_2=-(\gamma_2+d_2)i_2,\quad (\partial_t+\partial_a)i_{2,TF}=-(\gamma_{2,TF}+d_2)i_{2,TF},\quad (\partial_t+\partial_a)i_{2,TS}=-d_2i_{2,TS},\quad (\partial_t+\partial_a)i_3=-d_3i_3,\end{aligned}$$

with boundary conditions $i_1(t,0)=(1-h_1)SE_1/P$, $i_{1,TF}(t,0)=p_1h_1SE_1/P$, $i_{1,TS}(t,0)=(1-p_1)h_1SE_1/P$, $i_2(t,0)=(1-h_2)E_2+(1-h_{2,TF})E_{2,TF}$, $i_{2,TF}(t,0)=p_2h_2E_2+p_{2,TF}h_{2,TF}E_{2,TF}$, $i_{2,TS}(t,0)=(1-p_2)h_2E_2+(1-p_{2,TF})h_{2,TF}E_{2,TF}$ and $i_3(t,0)=E_3$. The admissible controls are

$$U=\big\{h\in L^\infty(0,T_f)^3:\ 0\le h_1\le h_1^{\max},\ 0\le h_2\le h_2^{\max},\ 0\le h_{2,TF}\le h_{2,TF}^{\max}\big\},$$

with positive measurable bounds $h_j^{\max}\le1$, and the objective, AIDS progression costs plus quadratic intervention costs over the horizon $T_f$, is

$$J(h)=\int_0^{T_f}\!\!\int_0^\infty B(a)\big[\gamma_2(a)i_2(t,a)+\gamma_{2,TF}(a)i_{2,TF}(t,a)\big]\,da\,dt+\int_0^{T_f}\big[C_1h_1^2+C_2h_2^2+C_3h_{2,TF}^2\big]\,dt,$$

with positive balancing coefficients $B$ and $C_1,C_2,C_3$. **Theorem (the source's Theorem 8.3).** If $\frac{T_f}{2}\sum_{j=1}^3\frac1{C_j}$ is sufficiently small, there is exactly one $h^*\in U$ minimizing $J$. The source gives no explicit threshold.

## Expansion

$\Gamma_1$ and $\Gamma_2$ are the probabilities of surviving stage 1 and stage 2 and progressing to the next stage, and $\Omega_j$ is the expected number of infections caused while in stage $j$ by one individual entering it in a fully susceptible population. $\mathcal R_0$ therefore sums the secondary infections produced along the progression path, primary $\to$ latency $\to$ AIDS, weighted by the probability of reaching each stage. Along characteristics the stage densities are explicit, $i_j(t,a)=E_j(t-a)D_j(a)$ for $t\ge a$, so the model reduces to Volterra equations for the boundary fluxes $E_j$. Global stability of $E^0$ follows from a comparison argument on these equations, and persistence from uniform weak persistence combined with the existence of the attractor.

## Sources

- Mboya Ba, Ramsès Djidjou-Demasse, Mountaga Lam, Jean-Jules Tewa, "Optimal intervention strategies of staged progression HIV infections through an age-structured model with probabilities of ART drop out", arXiv:1911.06703 (2019), Section 2 (model, Assumption 1.1, $\mathcal R_0$), Theorem 2.1, Proposition 2.2, Theorem 2.3, Section 4 (the controlled system (4.6)–(4.7), the objective $J$ and the admissible set $U$ of (4.9)), Proposition 7.3 and Theorem 8.3, <https://doi.org/10.48550/arXiv.1911.06703>.
