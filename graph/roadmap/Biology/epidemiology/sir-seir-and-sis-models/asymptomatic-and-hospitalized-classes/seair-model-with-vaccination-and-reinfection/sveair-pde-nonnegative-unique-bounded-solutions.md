# SVEAIR PDE: nonnegative, unique, bounded solutions

This page is about the reaction–diffusion version of the COVID-19 model with susceptible, vaccinated, latent, asymptomatic, symptomatic and recovered classes, leaky vaccination and reinfection, where each class also diffuses in a bounded domain. It asks whether its initial–boundary value problem has well-behaved solutions.

**Model.** With $N = S + V + E + A + I + R$ and force of infection $\lambda = \beta(A + \eta I)/N$ (symptomatic cases less infectious by the factor $\eta$),

$$\dot S = r_1\Lambda + c_2V - (k_1 + \lambda)S, \qquad \dot V = r_2\Lambda + c_1S - (k_2 + \phi_1\lambda)V,$$

$$\dot E = \lambda\,(S + \phi_1V + \phi_2R) - k_3E, \qquad \dot A = p\gamma E - k_4A, \qquad \dot I = q\gamma E + a_2\sigma A - k_5I, \qquad \dot R = a_1\sigma A + \theta I - (\mu + \phi_2\lambda)R,$$

where $\beta$ is the transmission rate, $\Lambda$ is the recruitment rate of non-infected individuals and $\mu$ is the natural death rate, a fraction $r_2 = 1 - r_1$ of recruits $\Lambda$ is vaccinated, susceptibles are vaccinated at rate $c_1$ and vaccine protection wanes at rate $c_2$, $\phi_1 = 1 - \epsilon$ for vaccine efficacy $\epsilon$, $\phi_2$ is the relative susceptibility of recovered individuals (reinfection), latents become asymptomatic or symptomatic with probabilities $p, q = 1-p$ at rate $\gamma$, asymptomatic cases recover or develop symptoms with probabilities $a_1, a_2 = 1-a_1$ at rate $\sigma$, symptomatic cases recover at rate $\theta$ and die of disease at rate $\delta$, and $k_1 = c_1 + \mu$, $k_2 = c_2 + \mu$, $k_3 = \mu + \gamma$, $k_4 = \mu + \sigma$, $k_5 = \mu + \delta + \theta$.

**Reaction–diffusion model.** On a bounded domain $\Sigma \subset \mathbb R^m$ with smooth boundary $\partial\Sigma$ and outward normal $n$, each compartment $X \in \{S, V, E, A, I, R\}$, now a function of position $x \in \Sigma$ and time $t \ge 0$, satisfies

$$\frac{\partial X}{\partial t} - \kappa_X\Delta X = f_X \quad (x \in \Sigma,\ t > 0), \qquad \frac{\partial X}{\partial n} = 0 \quad (x \in \partial\Sigma),$$

where $\kappa_X > 0$ is the diffusion rate of $X$, $\Delta$ is the Laplacian in $x$, and $f_X$ is the right-hand side of the equation for $\dot X$ above (the same reaction terms), with force of infection $\lambda(x,t) = \beta(A(x,t) + \eta I(x,t))/N$ and $N$ the total population. These are homogeneous Neumann boundary conditions. The initial data $X(x,0)$ are given functions on $\Sigma$.

**Theorem.** For the reaction–diffusion model above, with initial susceptible density $S(x,0) > 0$ for $x \in \Sigma$, solutions with nonnegative initial data are nonnegative, unique and bounded on $[0, \infty)$.

## Depends on

None.

## Proof depends on

- Local existence of a smooth solution, for which the source's proof of Theorem 2 (Section 4.1) cites Capasso (1993), Theorem B.17, or Mora (1983) and Smoller (1983).
- Nonnegativity of the solution, which the proof takes from Smoller (1983), Theorem 14.14.
- The boundedness argument, in which the proof follows Han (2020), Proposition 2.1.
- A bound on the $L^\infty$ norms depending on the initial data, from Dung (1997), Theorem 1, as applied in the proof.
- A bound independent of the initial data for large times, from Peng (2012), Lemma 3.1, as applied in the proof.
- Global existence of the bounded solution, for which the proof cites Capasso (1993).

## Expansion

*Source check.* Check the statement against the source's Theorem 2 (Section 4.1) and its proof: the spaces of initial data and of solutions, the norm in which solutions are bounded, and whether $N$ in $\lambda(x,t)$ is the local total $N(x,t)$.

## Sources

- Hamadjam Abboubakar, Reinhard Racke, Nicolas Schlosser, "ODE and PDE models for COVID-19, with reinfection and vaccination process for Cameroon and Germany", arXiv (2025). Section 2.1 (model (1)), Section 4.1 (reaction–diffusion system (12), initial data (13)), Theorem 2. <https://doi.org/10.48550/arXiv.2504.21613>. Published version: Discrete and Continuous Dynamical Systems - B 36(0) (2026), 302–334, <https://doi.org/10.3934/dcdsb.2026034>; locators above refer to arXiv:2504.21613v1.
