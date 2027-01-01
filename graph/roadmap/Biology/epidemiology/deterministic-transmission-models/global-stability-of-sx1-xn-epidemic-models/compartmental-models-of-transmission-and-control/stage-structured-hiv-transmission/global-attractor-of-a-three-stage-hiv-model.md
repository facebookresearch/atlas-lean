# Global attractor of a three-stage HIV model

This page concerns the well-posedness and long-time compactness of an HIV transmission model in which infected individuals pass through three stages and are structured by the time spent in their current stage. It asks what kind of solution semiflow the model generates.

**Model.** Susceptibles $S(t)$ are recruited at rate $\Lambda$ and die at rate $\mu$. Infected individuals pass through three successive HIV stages, $j=1$ (primary infection), $j=2$ (asymptomatic latency) and $j=3$ (AIDS), with densities $i_j(t,a)$ structured by the time $a$ spent in the current stage:

$$\begin{cases}
\dot S=\Lambda-\mu S-\dfrac SP\displaystyle\int_0^\infty\beta(a)\big(i_1+\varepsilon i_2+\delta i_3\big)(t,a)\,da,\\[4pt]
i_1(t,0)=\dfrac SP\displaystyle\int_0^\infty\beta(a)\big(i_1+\varepsilon i_2+\delta i_3\big)(t,a)\,da,\quad (\partial_t+\partial_a)i_1=-(\gamma_1+d_1)i_1,\\[4pt]
i_2(t,0)=\displaystyle\int_0^\infty\gamma_1i_1\,da,\quad(\partial_t+\partial_a)i_2=-(\gamma_2+d_2)i_2,\\[4pt]
i_3(t,0)=\displaystyle\int_0^\infty\gamma_2i_2\,da,\quad(\partial_t+\partial_a)i_3=-d_3i_3,
\end{cases}$$

with frequency-dependent incidence through the total population $P=S+\int_0^\infty(i_1+i_2+i_3)\,da$ and initial data $S(0)=S_0$, $i_j(0,a)=i_{j0}(a)$. Here $\beta(a)$ is stage-age-dependent infectivity. The factors $\varepsilon>0$ and $\delta\ge0$ scale infectivity in stages 2 and 3, and these signs keep the inflow $i_1(t,0)$ non-negative. The functions $\gamma_1(a)$ and $\gamma_2(a)$ are the rates of progression from stage 1 to stage 2 and from stage 2 to stage 3, and $d_1,d_2,d_3$ are the death rates in the three stages. The parameters satisfy the following conditions: $\Lambda,\mu>0$; $\beta,d_1,d_2,d_3,\gamma_1,\gamma_2$ are non-negative, essentially bounded functions on $(0,\infty)$ with $d_j\ge\mu$; $\beta$ and $\gamma_j$ are Lipschitz continuous almost everywhere; and for every $a>0$ there are ages beyond $a$ near which $\beta$, respectively $\gamma_j$, is positive.

**Theorem.** The model generates a unique strongly continuous, bounded dissipative and asymptotically smooth semiflow with a compact global attractor.

## Sources

- Mboya Ba, Ramsès Djidjou-Demasse, Mountaga Lam, Jean-Jules Tewa, "Optimal intervention strategies of staged progression HIV infections through an age-structured model with probabilities of ART drop out", arXiv:1911.06703 (2019), Section 2 (model, Assumption 1.1, $\mathcal R_0$), Theorem 2.1, <https://doi.org/10.48550/arXiv.1911.06703>.
