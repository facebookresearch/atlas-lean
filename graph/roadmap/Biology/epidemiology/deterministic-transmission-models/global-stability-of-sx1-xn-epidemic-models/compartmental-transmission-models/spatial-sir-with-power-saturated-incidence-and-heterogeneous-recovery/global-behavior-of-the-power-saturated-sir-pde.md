# Global behavior of the power-saturated SIR PDE

This page is about a spatial SIR epidemic model on a bounded region. Only infected individuals diffuse, incidence is a saturating power of the infected density, and the recovery rate varies in space. It asks whether solutions exist for all time and what they converge to.

**PDE model.** Let $\Omega \subset \mathbb R^n$ be bounded with smooth boundary $\partial\Omega$, and let $\overline\Omega = \Omega \cup \partial\Omega$. Let $S(t,x)$ and $I(t,x)$ be the spatial densities of susceptible and infected individuals at location $x \in \Omega$ and time $t \ge 0$; $S(t,\cdot)$ and $I(t,\cdot)$ denote these densities at time $t$ as functions of $x$. Let $\alpha,\tau,\kappa,p,q > 0$ be constants with $1 \le p \le q+1$. Here $\alpha$ is the diffusion parameter of infected individuals, and $\tau$, $\kappa$, $p$, $q$ are transmission parameters: $\tau I^p$ measures the force of infectiousness and $1/(1+\kappa I^q)$ the drop in infectiousness from behavioral change. The recovery rate $\lambda \in C_+(\overline\Omega)$ varies in space: $C_+(\overline\Omega)$ is the set of nonnegative continuous functions on $\overline\Omega$, and $\lambda(x) \ge \lambda_0 > 0$ for all $x \in \Omega$, for a constant $\lambda_0$. Let $L^1(\Omega)$ be the space of integrable functions on $\Omega$, and $L^1_+(\Omega)$ the set of its almost everywhere nonnegative elements. Let $S_0, I_0 \in L^1_+(\Omega)$ be nontrivial, that is, not zero almost everywhere. $\Delta$ is the Laplacian in $x$, $\Delta I = \sum_{i=1}^n \partial^2 I/\partial x_i^2$, and $\partial_\eta I$ is the derivative of $I$ along the outward unit normal $\eta$ to $\partial\Omega$. The initial data are $S(0,\cdot) = S_0$ and $I(0,\cdot) = I_0$. The constraint $p \le q + 1$ keeps the incidence per infective $\tau I^{p-1}S/(1+\kappa I^q)$ bounded in $I$.

**Theorem.** Under these assumptions, there is a unique global solution $S, I : [0,\infty) \to L^1_+(\Omega)$ of

$$\partial_t S = -\frac{\tau I^p}{1 + \kappa I^q}\,S, \qquad \partial_t I = \alpha\Delta I + \frac{\tau I^p}{1 + \kappa I^q}\,S - \lambda(x)I, \qquad \partial_\eta I = 0 \text{ on } \partial\Omega,$$

with $S(0,\cdot) = S_0$ and $I(0,\cdot) = I_0$, and, in $L^1(\Omega)$,

$$\lim_{t\to\infty} S(t,\cdot) = S_\infty \ge 0, \quad S_\infty \ne 0, \qquad \lim_{t\to\infty} I(t,\cdot) = 0.$$

Here $S_\infty \in L^1(\Omega)$ is the limit of $S(t,\cdot)$, $S_\infty \ge 0$ means it is nonnegative almost everywhere, and $S_\infty \ne 0$ means it is not zero almost everywhere.

## Depends on

None.

## Proof depends on

- [Global behavior of the power-saturated SIR ODE](global-behavior-of-the-power-saturated-sir-ode.md)

## Expansion

For the PDE, $S$ solves an ODE at each point and is decreasing; $\int_\Omega(S + I)$ is nonincreasing with derivative $-\int_\Omega\lambda I \le -\lambda_0\int_\Omega I$, which bounds $\int_0^\infty\|I\|_{L^1}dt$ and gives $I \to 0$ and a nonzero limit of $S$.

## Sources

- Pierre Magal, Glenn F. Webb, Yixiang Wu, "Spatial spread of epidemic diseases in geographical settings: Seasonal influenza epidemics in Puerto Rico", Discrete and Continuous Dynamical Systems - B 25 (2020), 2185–2202, <https://doi.org/10.3934/dcdsb.2019223>. Published version of arXiv:1801.01856, cited next; locators there refer to the arXiv version.
- Pierre Magal, Glenn F. Webb, Yixiang Wu, "Spatial Spread of Epidemic Diseases in Geographical Settings: Seasonal Influenza Epidemics in Puerto Rico", arXiv (2018). Theorem 4.4 (Appendix). <https://doi.org/10.48550/arXiv.1801.01856>
