# Global well-posedness of the SVEAIR age model

This page concerns the initial-value problem for the infection-age-structured SVEAIR model, in which exposed, asymptomatic and symptomatic individuals carry an age since entering their class. It asks whether this problem has a unique global nonnegative solution for nonnegative initial data.

**Model.** In a closed population of constant size $N_0$ with birth and death rate $\mu$, let $S$ be susceptible, $V$ vaccinated, $R$ removed, and let $e(t,\theta)$, $a(t,\theta)$, $i(t,\theta)$ be densities of exposed, asymptomatic infectious and symptomatic infectious individuals by age $\theta$ since entering their class. Time $t$ and age $\theta$ are measured in the same units (the source's scaled system). With force of infection $\beta(t) = \int_0^\infty \bigl(\beta_A(\theta) a(t,\theta) + \beta_I(\theta) i(t,\theta)\bigr)d\theta$, where $\beta_A$ and $\beta_I$ are the age-dependent transmission rates of asymptomatic and symptomatic infectious individuals, vaccination rate $p$, vaccine efficacy $\epsilon \in [0,1]$ against infection, and loss rate $\zeta\epsilon$ of vaccinated individuals,

$$
\begin{aligned}
S' &= \mu N_0 - (p + \beta + \mu) S, \qquad V' = pS - \bigl(\zeta\epsilon + (1-\epsilon)\beta + \mu\bigr)V,\\
(\partial_t + \partial_\theta) e &= -(k + \mu) e, \qquad e(t,0) = \beta(t)\bigl(S + (1-\epsilon)V\bigr),\\
(\partial_t + \partial_\theta) a &= -\bigl(\gamma_A\xi + \chi(1-\xi) + \mu\bigr) a, \qquad a(t,0) = \textstyle\int_0^\infty k q\, e\, d\theta,\\
(\partial_t + \partial_\theta) i &= -(\gamma_I + \mu)\, i, \qquad i(t,0) = \textstyle\int_0^\infty \bigl(k(1-q)\, e + \chi(1-\xi)\, a\bigr) d\theta,
\end{aligned}
$$

where the age-dependent rates are: $k$ leaving latency, $q$ the fraction becoming asymptomatic, $\chi$ symptom onset among asymptomatics (a fraction $\xi$ recovers at rate $\gamma_A$ instead), and $\gamma_I$ recovery of symptomatics. Assume $\beta_A, \beta_I, k, \gamma_A, \gamma_I, \chi \in L^\infty(\mathbb R_+; \mathbb R_+)$ and $q, \xi \in L^\infty(\mathbb R_+; [0,1])$, and $\mu, N_0 > 0$, $\zeta \ge 0$, $p \ge 0$; the source writes $p \in [0, 1]$, which is no restriction after rescaling time, since $p$ has the units of a rate.

**Initial data and solutions.** The problem is the system above with initial conditions $S(0) = S_0$, $V(0) = V_0$, $e(0,\cdot) = e_0$, $a(0,\cdot) = a_0$ and $i(0,\cdot) = i_0$. The removed class is $R(t) = N_0 - S(t) - V(t) - \int_0^\infty \bigl(e + a + i\bigr)(t,\theta)\,d\theta$, with $R(0) = R_0$, so the population size is $N_0 = S_0 + V_0 + R_0 + \int_0^\infty (e_0 + a_0 + i_0)\,d\theta$ and stays constant. Solutions are understood in integral form: integrating along the characteristics, on which $t - \theta$ is constant, expresses $e$, $a$, $i$ through their initial data and their boundary values at $\theta = 0$, and this reduces the problem to integral equations for $\beta(t)$, $a(t,0)$ and $i(t,0)$. The problem is globally well posed when, for every such initial datum, a unique solution exists for all $t \ge 0$ and depends continuously on the initial data.

**Theorem.** For nonnegative $S_0, V_0, R_0$ and nonnegative $e_0, a_0, i_0 \in L^1(\mathbb{R}_+)$, the problem is globally well posed, with $S, V \in C^1$ nonnegative and $e, a, i \in C(\mathbb{R}_+; L^1(\mathbb{R}_+))$ nonnegative.

## Depends on

None.

## Proof depends on

None.

## Sources

- Vasiliki Bitsouni, Nikolaos Gialelis and Vasilis Tsilidis, "An age-structured SVEAIR epidemiological model", *Mathematical Methods in the Applied Sciences* 47 (2024), 12460–12486, <https://doi.org/10.1002/mma.10165>. Preprint version: arXiv:2311.16049 (2023), Theorem 1, Proposition 1 and Corollary 1, <https://doi.org/10.48550/arXiv.2311.16049>.
