# Dimension one gives a nonnegative flux parameter

This page is about solving the steady-state equation of one state of an ODE reaction model for a flux parameter instead of for the state. It asks when the resulting expression for that flux parameter is guaranteed to be nonnegative.

**Setting.** Consider an ODE model $\dot x = S\,F(x, p)$ with states $x \in \mathbb R^N_{\ge 0}$, parameters $p$ (the flux parameters and the additional parameters together), stoichiometry matrix $S \in \mathbb Z^{N \times R}$ and flux vector $F$, where each flux is $F_l = k_l\,G_l(x, q)$ with a flux parameter $k_l > 0$, additional parameters $q$ and $G_l \ge 0$. The flux $F_l$ is an in-flux of $x_i$ when $S_{il} > 0$ and an out-flux of $x_i$ when $S_{il} < 0$. The steady-state equation of $x_i$ is $0 = \sum_j S_{ij}\,k_j\,G_j(x,q)$, the sum of its in-fluxes minus the sum of its out-fluxes. Solving it for a flux parameter $k_l$ with $S_{il} \neq 0$ gives

$$k_l = -\frac{1}{S_{il}\,G_l(x,q)}\sum_{j \neq l} S_{ij}\,k_j\,G_j(x,q).$$

**Proposition.** With $\mu_i, \nu_i$ the numbers of in- and out-fluxes of $x_i$ and $\dim(x_i) = \min(\mu_i, \nu_i)$, solving for the unique in- or out-flux parameter when $\dim(x_i) = 1$ gives a nonnegative expression.

## Expansion

The sign of the expression for $k_l$ is guaranteed when $k_l$ is the only flux of its sign in the equation of $x_i$.

## Sources

- M. Rosenblatt, J. Timmer, D. Kaschek, "Customized steady-state constraints for parameter estimation in non-linear ordinary differential equation models", Frontiers in Cell and Developmental Biology (2016), Section 2.3, text after Definition 6, <https://doi.org/10.3389/fcell.2016.00041>, PMCID PMC4863410.
