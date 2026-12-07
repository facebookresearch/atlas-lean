# Positivity of the SEIR transmission step

This page concerns the epidemic exchange between the compartments of a contact-structured SEIR model when the relaxation of contacts is switched off. It asks whether solutions that start from nonnegative densities keep their sign.

**Setting.** For each compartment $J \in \{S, E, I, R\}$, $f_J(\mathbf{z}, x, t)$ is the density of individuals with $x \ge 0$ social contacts at time $t \ge 0$, where $\mathbf{z}$ collects uncertain social parameters: $f_S$ is the density of susceptible, $f_E$ of exposed, $f_I$ of infected and $f_R$ of recovered individuals. The data are the initial densities $f_J(\mathbf{z}, x, 0)$. We write $\partial_t$ for the partial derivative with respect to $t$. Transmission depends on contacts through a kernel $\kappa(x, x_*) \ge 0$, which measures the impact of contacts between an individual with $x$ contacts and one with $x_*$ contacts, by the local incidence rate

$$K = K(f_S, f_I) = f_S(x)\int_0^\infty \kappa(x, x_*)\, f_I(x_*)\, dx_*.$$

The rate $\zeta(x)$ is the rate at which exposed individuals with $x$ contacts become infected, and $\gamma(x)$ is the rate at which infected individuals with $x$ contacts recover.

**Theorem.** For nonnegative rates $\zeta(x)$, $\gamma(x)$, solutions of the contact-structured SEIR system without relaxation ($\partial_t f_S = -K$, $\partial_t f_E = K - \zeta(x) f_E$, $\partial_t f_I = \zeta(x) f_E - \gamma(x) f_I$, $\partial_t f_R = \gamma(x) f_I$) with nonnegative data stay nonnegative for all $t \ge 0$.

## Depends on

None.

## Proof depends on

None.

## Expansion

In the transmission step $f_S$ solves a linear equation with nonnegative rate $\int \kappa f_I$, hence stays nonnegative, and $f_E$, $f_I$, $f_R$ are driven by nonnegative sources minus linear losses.

## Sources

- Jonathan Franceschi, Andrea Medaglia, Mattia Zanella, "On the optimal control of kinetic epidemic models with uncertain social features", Optimal Control Applications and Methods 45 (2024), 494–522, <https://doi.org/10.1002/oca.3029>. Published version of arXiv:2210.09201, cited next; locators there refer to the arXiv version.
- Jonathan Franceschi, Andrea Medaglia, Mattia Zanella, "On the optimal control of kinetic epidemic models with uncertain social features", arXiv (2022). Proposition 2.5. <https://doi.org/10.48550/arXiv.2210.09201>
