# Unique optimal ART control with drop-out

This page concerns an optimal control problem for antiretroviral therapy (ART) in a stage-structured HIV model with treatment drop-out. Stage-specific treatment proportions are chosen over a finite horizon to minimize AIDS progression and intervention costs. The page asks when this problem has a unique minimizer.

**Controlled model.** Susceptibles $S(t)$ are recruited at rate $\Lambda>0$ and die at rate $\mu>0$. Infected individuals pass through HIV stages $1$ (primary infection), $2$ (asymptomatic latency) and $3$ (AIDS), and their densities are structured by the time $a$ spent in the current stage. Treatment splits stages $1$ and $2$ into untreated classes $i_j$, treatment-failure or drop-out classes $i_{j,TF}$ and treatment-success classes $i_{j,TS}$ ($j=1,2$), and $i_3$ is the density of the AIDS stage. In this model:

- $\beta(a)$ is stage-age-dependent infectivity, and the factors $\varepsilon>0$ and $\delta\ge0$ scale infectivity in stages 2 and 3.
- $\gamma_1(a)$ and $\gamma_2(a)$ are the rates of progression from stage 1 to stage 2 and from stage 2 to stage 3, and drop-outs progress at rates $\gamma_{1,TF}(a)$, $\gamma_{2,TF}(a)$.
- $d_1,d_2,d_3$ are the death rates in the three stages.
- All rates are non-negative, essentially bounded functions on $(0,\infty)$, with $d_j\ge\mu$.

The controls $h=(h_1,h_2,h_{2,TF})$ are functions of time on $(0,T_f)$, where $T_f$ is the length of the control horizon. They are the proportions put on ART at stage 1, at stage 2 among those untreated at stage 1, and at stage 2 among stage-1 drop-outs. The numbers $p_1,p_2,p_{2,TF}\in[0,1]$ are the corresponding drop-out probabilities. Let $E_1=\int_0^\infty\beta\,[i_1+i_{1,TF}+\varepsilon(i_2+i_{2,TF})+\delta i_3]\,da$, $E_2=\int_0^\infty\gamma_1i_1\,da$, $E_{2,TF}=\int_0^\infty\gamma_{1,TF}i_{1,TF}\,da$ and $E_3=\int_0^\infty(\gamma_2i_2+\gamma_{2,TF}i_{2,TF})\,da$. The total population is $P=S+\int_0^\infty(i_1+i_2+i_3+i_{1,TF}+i_{2,TF}+i_{1,TS}+i_{2,TS})\,da$. The controlled system is

$$\begin{aligned}&\dot S=\Lambda-\mu S-SE_1/P,\qquad (\partial_t+\partial_a)i_1=-(\gamma_1+d_1)i_1,\quad (\partial_t+\partial_a)i_{1,TF}=-(\gamma_{1,TF}+d_1)i_{1,TF},\quad (\partial_t+\partial_a)i_{1,TS}=-d_1i_{1,TS},\\&(\partial_t+\partial_a)i_2=-(\gamma_2+d_2)i_2,\quad (\partial_t+\partial_a)i_{2,TF}=-(\gamma_{2,TF}+d_2)i_{2,TF},\quad (\partial_t+\partial_a)i_{2,TS}=-d_2i_{2,TS},\quad (\partial_t+\partial_a)i_3=-d_3i_3,\end{aligned}$$

with boundary conditions $i_1(t,0)=(1-h_1)SE_1/P$, $i_{1,TF}(t,0)=p_1h_1SE_1/P$, $i_{1,TS}(t,0)=(1-p_1)h_1SE_1/P$, $i_2(t,0)=(1-h_2)E_2+(1-h_{2,TF})E_{2,TF}$, $i_{2,TF}(t,0)=p_2h_2E_2+p_{2,TF}h_{2,TF}E_{2,TF}$, $i_{2,TS}(t,0)=(1-p_2)h_2E_2+(1-p_{2,TF})h_{2,TF}E_{2,TF}$ and $i_3(t,0)=E_3$. The admissible controls are

$$U=\big\{h\in L^\infty(0,T_f)^3:\ 0\le h_1\le h_1^{\max},\ 0\le h_2\le h_2^{\max},\ 0\le h_{2,TF}\le h_{2,TF}^{\max}\big\},$$

where $L^\infty(0,T_f)$ is the space of essentially bounded functions on $(0,T_f)$ and $h_1^{\max},h_2^{\max},h_{2,TF}^{\max}$ are positive measurable bounds that are at most $1$. The objective counts AIDS progression costs plus quadratic intervention costs over the horizon $T_f$:

$$J(h)=\int_0^{T_f}\!\!\int_0^\infty B(a)\big[\gamma_2(a)i_2(t,a)+\gamma_{2,TF}(a)i_{2,TF}(t,a)\big]\,da\,dt+\int_0^{T_f}\big[C_1h_1^2+C_2h_2^2+C_3h_{2,TF}^2\big]\,dt.$$

In this objective, $B$ and $C_1,C_2,C_3$ are positive balancing coefficients, and the states are the solution of the controlled system for the control $h$.

**Theorem.** If $\frac{T_f}{2}\sum_{j=1}^3\frac1{C_j}$ is sufficiently small, there is exactly one $h^*\in U$ minimizing $J$. No explicit threshold is given.

## Sources

- Mboya Ba, Ramsès Djidjou-Demasse, Mountaga Lam, Jean-Jules Tewa, "Optimal intervention strategies of staged progression HIV infections through an age-structured model with probabilities of ART drop out", arXiv:1911.06703 (2019), Section 2 (model, Assumption 1.1), Section 4 (the controlled system (4.6)–(4.7), the objective $J$ and the admissible set $U$ of (4.9)), Section 8, Theorem 8.3, <https://doi.org/10.48550/arXiv.1911.06703>.
