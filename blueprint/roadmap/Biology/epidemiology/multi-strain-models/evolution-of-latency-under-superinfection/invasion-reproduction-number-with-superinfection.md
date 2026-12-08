# Invasion reproduction number with superinfection

A mutant strain with a different latency enters a resident SIIRS epidemic at its endemic equilibrium. The mutant can also superinfect hosts in the first infection stage. This page defines the number that decides whether such a mutant can invade the resident.

**Resident model (SIIRS).** Fractions $S, I_1, I_2, R$ of a constant population (susceptible, first infection stage, second infection stage, recovered) satisfy

$$\dot S = \delta - \alpha_1 S I_1 - \alpha_2 S I_2 - \delta S + \mu R,\quad \dot I_1 = \alpha_1 S I_1 + \alpha_2 S I_2 - (\nu_1+\delta) I_1,$$

$$\dot I_2 = \nu_1 I_1 - (\nu_2+\delta) I_2,\quad \dot R = \nu_2 I_2 - (\mu+\delta) R,$$

with birth = death rate $\delta$, stage transmission rates $\alpha_i$, progression rates $\nu_i$, and loss of immunity $\mu$. The first-stage rates depend on a latency trait $\lambda \ge 0$:

$$\alpha_1[\lambda] = b_1 F[\lambda]^{-b_2} + \alpha_{1,\infty}, \qquad \nu_1[\lambda] = c_1 F[\lambda]^{-c_2} + \nu_{1,\infty},$$

with $F[0] = 1$, $F[\infty] = \infty$, $F' > 0$ and non-negative constants. If the basic reproduction number exceeds $1$ there is a unique, locally stable endemic equilibrium $(\hat S, \hat I_1, \hat I_2, \hat R)$ with

$$\hat S = \Bigl(\tfrac{\alpha_1}{\nu_1+\delta} + \tfrac{\nu_1}{\nu_1+\delta}\tfrac{\alpha_2}{\nu_2+\delta}\Bigr)^{-1}, \quad \hat I_1 = \frac{1 - \hat S}{1 + \frac{\nu_1}{\nu_2+\delta} + \frac{\nu_2}{\delta+\mu}\frac{\nu_1}{\nu_2+\delta}}, \quad \hat I_2 = \frac{\nu_1}{\nu_2+\delta}\hat I_1 .$$

**Superinfection.** A mutant with latency $\lambda^*$ ($\alpha_1^* = \alpha_1[\lambda^*]$, $\nu_1^* = \nu_1[\lambda^*]$) infects susceptibles and also superinfects resident first-stage hosts with relative propensity $\sigma > 0$, immediately replacing the resident strain. Mutant first-stage hosts are likewise superinfected by the resident. Second-stage and recovered hosts cannot be superinfected, and immunity is cross-protective. The invasion reproduction number $\mathcal{R}_0[\lambda,\lambda^*]$ is the expected number of new mutant infections that one mutant first-stage infection produces in the resident population with latency $\lambda$ at its endemic equilibrium.

**Definition.** Linearizing the mutant equations at the resident equilibrium and applying the next-generation method gives
$$\mathcal{R}_0[\lambda,\lambda^*] = \left( \frac{\alpha_1^*}{\nu_1^* + \delta + \sigma \Lambda} + \frac{\nu_1^*}{\nu_1^* + \delta + \sigma \Lambda}\cdot\frac{\alpha_2}{\nu_2+\delta} \right) \bigl(\hat S + \sigma \hat I_1\bigr), \qquad \Lambda = \alpha_1 \hat I_1 + \alpha_2 \hat I_2,$$
with resident quantities evaluated at $\lambda$. The mutant invades iff $\mathcal{R}_0[\lambda,\lambda^*] > 1$.

## Expansion

Without superinfection the mutant's fitness is its basic reproduction number times $\hat S$. Superinfection adds the resident first-stage pool $\sigma\hat I_1$ as extra resource for the mutant and the loss rate $\sigma\Lambda$ from being displaced while in the first stage. Both depend on the resident trait, making selection frequency-dependent.

## Depends on

None.

## Proof depends on

None.

## Sources

- C. M. Saad-Roy, B. T. Grenfell, S. A. Levin, L. Pellis, H. B. Stage, P. van den Driessche, N. S. Wingreen, "Superinfection and the evolution of an initial asymptomatic stage", Royal Society Open Science 8 (2021) 202212, Section 2, Equation (2.3), <https://doi.org/10.1098/rsos.202212>, PMCID PMC7890506.
