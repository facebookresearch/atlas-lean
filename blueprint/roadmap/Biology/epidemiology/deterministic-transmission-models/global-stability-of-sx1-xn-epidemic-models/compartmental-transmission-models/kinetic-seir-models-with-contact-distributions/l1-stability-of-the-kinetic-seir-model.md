# L1 stability of the kinetic SEIR model

This page concerns the full kinetic SEIR model, in which epidemic transmission is coupled with the relaxation of social contacts. It asks how far apart two of its solutions can drift in $L^1$, and so whether a solution is fixed by its initial data.

**Model.** For each compartment $J \in \{S, E, I, R\}$ (susceptible, exposed, infected, recovered), $f_J(\mathbf{z}, x, t)$ is the density of individuals with $x \ge 0$ social contacts at time $t \ge 0$, where $\mathbf{z}$ collects uncertain social parameters. We write $\partial_t$ and $\partial_x$ for the partial derivatives with respect to $t$ and $x$, and $\mathbb{R}_+ = [0, \infty)$. Contact behavior relaxes on a time scale $\tau > 0$ through the Fokker–Planck operator

$$Q_J(f_J) = \partial_x\Big[A_J(\mathbf{z},x) f_J + \partial_x\big(B_J(\mathbf{z},x) f_J\big)\Big], \qquad A_J = \frac{\mu}{2\delta}x^{1-\alpha(\delta)}\Big[\Big(\frac{x}{m_J}\Big)^{\delta} - 1\Big], \quad B_J = \frac{\sigma^2}{2}x^{2-\alpha(\delta)},$$

with no-flux boundary conditions at $x = 0$. Here $\mu > 0$ is a constant that bounds the size of an elementary change in the number of contacts, $\sigma^2 > 0$ is the variance scale of the random part of that change, $\delta = \delta(\mathbf{z}) \in [-1, 1]$ shapes the tail of the equilibrium contact distribution, $\alpha(\delta) = (1 + \delta)/2$, and $m_J = \int_0^\infty x f_J\, dx \big/ \int_0^\infty f_J\, dx$ is the mean number of contacts in compartment $J$. The operator conserves mass. Transmission depends on contacts through a kernel $\kappa(x, x_*) \ge 0$, which measures the impact of contacts between an individual with $x$ contacts and one with $x_*$ contacts. With $\zeta > 0$ the rate at which exposed individuals become infected and $\gamma > 0$ the recovery rate, the kinetic model is

$$\partial_t f_S = -K(f_S, f_I) + \tfrac1\tau Q_S(f_S), \qquad \partial_t f_E = K(f_S, f_I) - \zeta f_E + \tfrac1\tau Q_E(f_E),$$

$$\partial_t f_I = \zeta f_E - \gamma f_I + \tfrac1\tau Q_I(f_I), \qquad \partial_t f_R = \gamma f_I + \tfrac1\tau Q_R(f_R), \qquad K(f_S, f_I) = f_S(x)\int_0^\infty \kappa(x, x_*)\, f_I(x_*)\, dx_*.$$

For a function $h$ of $x$, $\|h\|_{L^1(\mathbb{R}_+)} = \int_0^\infty |h|\, dx$, and $L^1$ data are initial densities $f_J(\cdot, 0)$ with finite such norm. $\|\kappa\|_{L^\infty}$ is the essential supremum of $|\kappa(x, x_*)|$ over $x, x_* \ge 0$, and $\bar\kappa > 0$ is a constant. The functions $f_J$ and $g_J$ denote the compartment densities of two solutions, $f_J(\cdot, t)$ is the density at time $t$ as a function of $x$ for fixed $\mathbf{z}$, and the sums run over $J \in \{S, E, I, R\}$.

**Theorem.** For constant $\zeta, \gamma > 0$ and $\|\kappa\|_{L^\infty} \le \bar\kappa$, any two solutions with nonnegative $L^1$ initial data satisfy, for some $C^{\max} > 0$,

$$\sum_{J} \|f_J(\cdot, t) - g_J(\cdot, t)\|_{L^1(\mathbb{R}_+)} \le e^{C^{\max} t}\sum_{J}\|f_J(\cdot, 0) - g_J(\cdot, 0)\|_{L^1(\mathbb{R}_+)},$$

so the kinetic model has at most one solution for given initial data, uniformly in the uncertain parameters $\mathbf{z}$.

## Depends on

- [Solution of the closed SEIR system for times t ≥ 0](../../../../sir-seir-and-sis-models/seir-epidemic-model/is-solution.md)

## Proof depends on

- [L1 contraction of contact relaxation](l1-contraction-of-contact-relaxation.md)
- [Positivity of the SEIR transmission step](positivity-of-the-seir-transmission-step.md)

## Expansion

For uniqueness, subtract the equations for two solutions, write $K(f_S, f_I) - K(g_S, g_I) = (f_S - g_S)\int\kappa f_I + g_S\int\kappa (f_I - g_I)$, bound it in $L^1$ by $\bar\kappa$ times the masses, use the contraction of $Q_J$, and close with Gronwall's inequality. The proof uses time-uniform $L^1$ bounds on $f_I$ and $g_S$, which hold for nonnegative data by [L1 contraction of contact relaxation](l1-contraction-of-contact-relaxation.md), [Positivity of the SEIR transmission step](positivity-of-the-seir-transmission-step.md) and conservation of the total mass, while signed data can blow up in finite time. The cited theorem asks only for $L^1$ data and also lists a rate $\beta$ that its system does not contain.

## Sources

- Jonathan Franceschi, Andrea Medaglia, Mattia Zanella, "On the optimal control of kinetic epidemic models with uncertain social features", Optimal Control Applications and Methods 45 (2024), 494–522, <https://doi.org/10.1002/oca.3029>. Published version of arXiv:2210.09201, cited next; locators there refer to the arXiv version.
- Jonathan Franceschi, Andrea Medaglia, Mattia Zanella, "On the optimal control of kinetic epidemic models with uncertain social features", arXiv (2022). Theorem 2.6. <https://doi.org/10.48550/arXiv.2210.09201>
