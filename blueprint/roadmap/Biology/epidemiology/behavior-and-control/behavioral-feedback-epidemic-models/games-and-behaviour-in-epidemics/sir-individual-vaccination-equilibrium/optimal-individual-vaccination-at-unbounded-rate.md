# Optimal individual vaccination at unbounded rate

This page treats a single susceptible individual facing an SIR epidemic under a given societal vaccination policy, when vaccination capacity is unlimited. It asks which timing of vaccination minimizes the individual's expected cost of infection and vaccination.

**Setting.** An epidemic without vital dynamics follows the SIR model with vaccination, written with measures to allow instantaneous vaccination:

$$
\begin{cases}
dS(t) = -\beta S(t) I(t)\,dt - dU(t), & S(0^-) = S_{0^-},\\
dI(t) = \big(\beta S(t) I(t) - \gamma I(t)\big)\,dt, & I(0^-) = I_{0^-},
\end{cases}
$$

Here $S(t)$ and $I(t)$ are the proportions of the population in the Susceptible and Infected classes, $S_{0^-}$ and $I_{0^-}$ are their initial values, $\beta > 0$ is the infection rate and $\gamma > 0$ the recovery rate. The state $(S, I)$ lies in the closure of $\Omega = \{(S,I) : S, I > 0,\ S + I < 1\}$, and $U$ is a nondecreasing societal vaccination policy: $U(t) = \int_{0^-}^{t} dU(\tau)$ is the proportion of the population vaccinated by time $t$. A single susceptible individual cannot influence $U$. Its cumulative probability of infection by time $t$ is

$$
\varphi_I(t) = 1 - \exp\Big(-\int_{0^-}^{t} \beta I(\tau)\,d\tau\Big),
$$

and $\varphi_I(\infty)$ is its limit as $t \to \infty$.

Infection costs $r_I > 0$ and vaccination (lifelong immunity, including perceived side effects) costs $r_V > 0$. A mixed strategy is the CDF $\varphi_V$ of the vaccination time ($\varphi_V(0^-) = 0$, $\varphi_V(\infty) \le 1$; mass $1 - \varphi_V(\infty)$ means never vaccinating). Its expected cost is

$$
J(\varphi_V) = r_I\,\varphi_I(\infty) + \int_{0^-}^{\infty} \Big[r_V - r_I\varphi_I(\infty) + (r_I - r_V)\varphi_I(t)\Big]\,d\varphi_V(t).
$$

The vaccination rate is unbounded: there is no capacity limit, so the measure $d\varphi_V$ may contain Dirac masses. The symbol $\delta_0$ denotes the Dirac mass at time $0$, so $d\varphi_V = \alpha\,\delta_0$ means vaccinating at time $0$ with probability $\alpha$ and never vaccinating otherwise.

**Theorem.** The minimizer $\varphi_V^*$ of $J$ is:

1. $\varphi_V^* \equiv 0$ (never vaccinate) if $r_I\,\varphi_I(\infty) < r_V$;
2. $d\varphi_V^* = \delta_0$ (vaccinate immediately) if $r_I\,\varphi_I(\infty) > r_V$;
3. $d\varphi_V^* = \alpha\,\delta_0$ with any $\alpha \in [0,1]$ if $r_I\,\varphi_I(\infty) = r_V$.

## Depends on

- [Final-size equation of the SIR model](../../../../sir-seir-and-sis-models/kermack-mckendrick-sir-model/final-size-eq.md)

## Proof depends on

None.

## Expansion

Since $J$ is linear in the measure $d\varphi_V$, the optimal strategy places mass only where the integrand $g(t) = r_V - r_I\varphi_I(\infty) + (r_I - r_V)\varphi_I(t)$ is negative. Because $\varphi_I$ is nondecreasing, $g$ is nondecreasing when $r_I > r_V$, so the set where vaccination pays is an initial interval. Without a capacity constraint all mass moves to $t = 0$.

## Sources

- Laetitia Laguzet, Gabriel Turinici, "Individual Vaccination as Nash Equilibrium in a SIR Model with Application to the 2009–2010 Influenza A (H1N1) Epidemic in France", Bulletin of Mathematical Biology 77 (2015), 1955–1984, <https://doi.org/10.1007/s11538-015-0111-7>. Published version of arXiv:2410.03567, cited next; locators there refer to the arXiv version.
- Laetitia Laguzet, Gabriel Turinici, *Individual vaccination as Nash equilibrium in a SIR model with application to the 2009-10 Influenza A(H1N1) epidemic in France*, arXiv 2024. Appendix C, Theorem 2 (case $u_{\max} = \infty$). <https://doi.org/10.48550/arXiv.2410.03567>
