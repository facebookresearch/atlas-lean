# SIR model with infection-blocking and disease-blocking vaccination

**Model.** In an SIR model with births and deaths (rates $\mu = \nu$, population normalized to one), a fraction $w$ of newborns receives a vaccine that blocks infection (whole-cell-type, entering $R$) and a fraction $a$ receives a vaccine that blocks disease but not infection (acellular-type, entering a vaccinated class $V$), with $w + a \le 1$. Unvaccinated susceptibles $S$ are infected at rate $\beta(I_s + I_a)$ and become symptomatic ($I_s$) with probability $\sigma$ or asymptomatic ($I_a$) otherwise; vaccinated individuals in $V$ are infected at the same rate but always asymptomatically. Symptomatic and asymptomatic infections are equally infectious and recover at rates $\gamma_s, \gamma_a$; immunity wanes at rate $\omega$. The model is

$$\begin{aligned}
S' &= \mu(1 - w - a) - \beta(I_s + I_a)S + \omega R - \nu S,\\
I_s' &= \beta\sigma(I_s + I_a)S - (\gamma_s + \nu) I_s,\\
I_a' &= \beta(1 - \sigma)(I_s + I_a)S + \beta(I_s + I_a)V - (\gamma_a + \nu) I_a,\\
V' &= \mu a - \beta(I_s + I_a)V - \nu V,\\
R' &= \mu w + \gamma_s I_s + \gamma_a I_a - \omega R - \nu R .
\end{aligned}$$

**Auxiliary properties** (derived here, not stated in the source). The vector field keeps the total population at one: its five components sum to zero at every state whose coordinates sum to one. Assume $\omega + \nu > 0$, $\gamma_s + \nu > 0$ and $\gamma_a + \nu > 0$. The infection-free equilibrium is

$$S^* = 1 - a - \frac{\nu w}{\omega + \nu}, \qquad V^* = a, \qquad R^* = \frac{\nu w}{\omega + \nu}.$$

With the new-infection and transition matrices of the infected compartments $(I_s, I_a)$,

$$F = \beta\begin{pmatrix} \sigma S^* & \sigma S^* \\ (1-\sigma)S^* + V^* & (1-\sigma)S^* + V^* \end{pmatrix}, \qquad V_{\text{tr}} = \operatorname{diag}(\gamma_s + \nu,\ \gamma_a + \nu),$$

the reproduction number $R_v$ of the vaccinated population, the spectral radius of $F V_{\text{tr}}^{-1}$, is

$$R_v = \beta\left[\frac{\sigma S^*}{\gamma_s + \nu} + \frac{(1 - \sigma)S^* + V^*}{\gamma_a + \nu}\right].$$

In particular, if $\gamma_s = \gamma_a = \gamma$,

$$R_v = \frac{\beta}{\gamma + \nu}\left(1 - \frac{\nu w}{\omega + \nu}\right).$$

If moreover $\nu > 0$, with distances in the sup norm on $\mathbb{R}^5$: when $R_v < 1$, for every $\varepsilon > 0$ there is $\delta > 0$ such that every solution on an interval $[0, T]$ that starts within $\delta$ of the infection-free equilibrium stays within $\varepsilon$ of it, and every state close enough to it starts a solution on $[0, \infty)$ that converges to it; when $R_v > 1$, there is $\varepsilon > 0$ such that states arbitrarily close to it start solutions on some interval $[0, T]$, $T > 0$, that end at distance at least $\varepsilon$ from it.

## Sources

- Althouse BM, Scarpino SV, "Asymptomatic transmission and the resurgence of Bordetella pertussis" (2015), Methods, "The model", Equations (1)–(5), and Additional file 1 ("Steady-state Equilibria", "Calculating R0", Eq. (28)); the infection-free equilibrium and $R_v$ are derived here from Equations (1)–(5) by the next-generation method, <https://doi.org/10.1186/s12916-015-0382-8>, PMCID PMC4482312.
