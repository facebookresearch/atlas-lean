# SVEAIR PDE: global stability of the DFE

This page is about the reaction–diffusion version of the COVID-19 model with susceptible, vaccinated, latent, asymptomatic, symptomatic and recovered classes, leaky vaccination and reinfection. It asks when every solution of this reaction–diffusion model tends to its spatially homogeneous disease-free equilibrium (DFE).

**Model.** With $N = S + V + E + A + I + R$ and force of infection $\lambda = \beta(A + \eta I)/N$ (symptomatic cases less infectious by the factor $\eta$),

$$\dot S = r_1\Lambda + c_2V - (k_1 + \lambda)S, \qquad \dot V = r_2\Lambda + c_1S - (k_2 + \phi_1\lambda)V,$$

$$\dot E = \lambda\,(S + \phi_1V + \phi_2R) - k_3E, \qquad \dot A = p\gamma E - k_4A, \qquad \dot I = q\gamma E + a_2\sigma A - k_5I, \qquad \dot R = a_1\sigma A + \theta I - (\mu + \phi_2\lambda)R,$$

where $\beta$ is the transmission rate, $\Lambda$ is the recruitment rate of non-infected individuals and $\mu$ is the natural death rate, a fraction $r_2 = 1 - r_1$ of recruits $\Lambda$ is vaccinated, susceptibles are vaccinated at rate $c_1$ and vaccine protection wanes at rate $c_2$, $\phi_1 = 1 - \epsilon$ for vaccine efficacy $\epsilon$, $\phi_2$ is the relative susceptibility of recovered individuals (reinfection), latents become asymptomatic or symptomatic with probabilities $p, q = 1-p$ at rate $\gamma$, asymptomatic cases recover or develop symptoms with probabilities $a_1, a_2 = 1-a_1$ at rate $\sigma$, symptomatic cases recover at rate $\theta$ and die of disease at rate $\delta$, and $k_1 = c_1 + \mu$, $k_2 = c_2 + \mu$, $k_3 = \mu + \gamma$, $k_4 = \mu + \sigma$, $k_5 = \mu + \delta + \theta$.

**Disease-free state and threshold.** The disease-free equilibrium is $(S_0, V_0, 0, 0, 0, 0)$ with

$$S_0 = \frac{(c_2r_2 + r_1k_2)\Lambda}{k_1k_2 - c_1c_2}, \qquad V_0 = \frac{(k_1r_2 + c_1r_1)\Lambda}{k_1k_2 - c_1c_2}, \qquad S_0 + V_0 = N_0 = \frac\Lambda\mu,$$

and, with $N_1 = S_0 + \phi_1V_0$, the control reproduction number (spectral radius of the next-generation matrix) is

$$\mathcal R_c = \frac{N_1}{N_0}\,\frac{\beta\gamma}{k_3}\Big(\frac{p}{k_4} + \frac{\eta\,(a_2p\sigma + k_4q)}{k_4k_5}\Big).$$

**Reaction–diffusion model.** On a bounded domain $\Sigma \subset \mathbb R^m$ with smooth boundary $\partial\Sigma$ and outward normal $n$, each compartment $X \in \{S, V, E, A, I, R\}$, now a function of position $x \in \Sigma$ and time $t \ge 0$, satisfies

$$\frac{\partial X}{\partial t} - \kappa_X\Delta X = f_X \quad (x \in \Sigma,\ t > 0), \qquad \frac{\partial X}{\partial n} = 0 \quad (x \in \partial\Sigma),$$

where $\kappa_X > 0$ is the diffusion rate of $X$, $\Delta$ is the Laplacian in $x$, and $f_X$ is the right-hand side of the equation for $\dot X$ above (the same reaction terms), with force of infection $\lambda(x,t) = \beta(A(x,t) + \eta I(x,t))/N$ and $N$ the total population. These are homogeneous Neumann boundary conditions. The spatially homogeneous disease-free state is the constant state equal to $(S_0, V_0, 0, 0, 0, 0)$ at every $x \in \Sigma$.

**Theorem.** If $\mathcal R_c < 1$, then for the reaction–diffusion model above the spatially homogeneous disease-free state is globally stable under the analogous pointwise condition $\frac{N_1}{N_0} \ge \frac{S(x,t) + \phi_1V(x,t) + \phi_2R(x,t)}{N}$ for all $x \in \Sigma$ and $t \ge 0$ along solutions.

## Depends on

- [Basic reproduction number of the next-generation matrix](../../../reproduction-numbers/next-generation-matrix-and-the-basic-reproductio/r0.md)
- [SVEAIR PDE: nonnegative, unique, bounded solutions](sveair-pde-nonnegative-unique-bounded-solutions.md)

## Proof depends on

- [SVEAIR ODE: global stability of the DFE](sveair-ode-global-stability-of-the-dfe.md)
- [SVEAIR PDE: nonnegative, unique, bounded solutions](sveair-pde-nonnegative-unique-bounded-solutions.md)

## Sources

- Hamadjam Abboubakar, Reinhard Racke, Nicolas Schlosser, "ODE and PDE models for COVID-19, with reinfection and vaccination process for Cameroon and Germany", arXiv (2025). Section 2.1 (model (1), disease-free equilibrium (3), $\mathcal R_c$ (5)), Section 4.1 (reaction–diffusion system (12)), Section 4.2 (Theorem 4, condition (26)). <https://doi.org/10.48550/arXiv.2504.21613>. Published version: Discrete and Continuous Dynamical Systems - B 36(0) (2026), 302–334, <https://doi.org/10.3934/dcdsb.2026034>; locators above refer to arXiv:2504.21613v1.
