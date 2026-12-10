# Nonnegative heads fix a nonnegative steady state

This page is about one steady-state equation of an ODE reaction model, solved for its own state as a quotient of in- and out-fluxes. It asks when known values of the states in that quotient fix a nonnegative steady-state value of the state.

**Setting.** Consider an ODE model $\dot x = S\,F(x, p)$ with states $x \in \mathbb R^N_{\ge 0}$, parameters $p$ (the flux parameters and the additional parameters together), stoichiometry matrix $S \in \mathbb Z^{N \times R}$ and flux vector $F$, where each flux is $F_l = k_l\,G_l(x, q)$ with a flux parameter $k_l > 0$, additional parameters $q$ and $G_l \ge 0$. Assume every out-flux of a state $x_i$ is at least linear in $x_i$, so the steady-state equation of $x_i$ can be written

$$0 = \sum \mathrm{in}_i - x_i \sum \mathrm{out}_i, \qquad\text{that is}\qquad x_i = \frac{\sum \mathrm{in}_i}{\sum \mathrm{out}_i}, \tag{$*$}$$

with nonnegative functions $\mathrm{in}_i, \mathrm{out}_i$ of the states and parameters and $\sum\mathrm{out}_i > 0$.

- A **head** of $x_i$ is a state that occurs on the right-hand side of $(*)$; $h(x_i)$ is the set of heads ($x_i$ itself may belong to it, when $(*)$ is nonlinear in $x_i$).

**Proposition.** If nonnegative steady-state values of all heads of $x_i$ are known, $(*)$ gives a nonnegative steady-state value of $x_i$; in particular this holds when $h(x_i) = \emptyset$.

## Expansion

The right-hand side of $(*)$ is built from nonnegative quantities, and sums, products and quotients of nonnegative quantities stay nonnegative.

## Sources

- M. Rosenblatt, J. Timmer, D. Kaschek, "Customized steady-state constraints for parameter estimation in non-linear ordinary differential equation models", Frontiers in Cell and Developmental Biology (2016), Section 2, Proposition 1, <https://doi.org/10.3389/fcell.2016.00041>, PMCID PMC4863410.
