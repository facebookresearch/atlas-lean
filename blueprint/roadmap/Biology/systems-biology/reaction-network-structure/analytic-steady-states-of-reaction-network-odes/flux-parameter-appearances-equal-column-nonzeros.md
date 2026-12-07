# Flux parameter appearances equal column nonzeros

This page is about splitting cycles of a steady-state graph by solving one steady-state equation for a flux parameter. It asks in how many steady-state equations that flux parameter appears, and so where its expression must be substituted.

**Setting.** Consider an ODE model $\dot x = S\,F(x, p)$ with states $x \in \mathbb R^N_{\ge 0}$, parameters $p$ (the flux parameters and the additional parameters together), stoichiometry matrix $S \in \mathbb Z^{N \times R}$ and flux vector $F$, where each flux is $F_l = k_l\,G_l(x, q)$ with a flux parameter $k_l > 0$, additional parameters $q$ and $G_l \ge 0$. The steady-state equations are $0 = \sum_j S_{ij}\,k_j\,G_j(x,q)$ for $i = 1, \dots, N$. Assume every out-flux of a state $x_i$ is at least linear in $x_i$, so the steady-state equation of $x_i$ can be written

$$0 = \sum \mathrm{in}_i - x_i \sum \mathrm{out}_i, \qquad\text{that is}\qquad x_i = \frac{\sum \mathrm{in}_i}{\sum \mathrm{out}_i}, \tag{$*$}$$

with nonnegative functions $\mathrm{in}_i, \mathrm{out}_i$ of the states and parameters and $\sum\mathrm{out}_i > 0$.

- A **head** of $x_i$ is a state that occurs on the right-hand side of $(*)$; $h(x_i)$ is the set of heads.
- The **steady-state graph** has the states as nodes and an edge $x_j \to x_i$ whenever $x_j \in h(x_i)$; a cycle is a directed cycle of this graph, self-loops included.

**Cycle splitting.** A cycle can be split by solving the equation of a cycle state $x_i$ for a flux parameter,

$$k_l = -\frac{1}{S_{il}\,G_l(x,q)}\sum_{j \neq l} S_{ij}\,k_j\,G_j(x,q).$$

**Proposition.** The number of steady-state equations in which $k_l$ appears equals the number of nonzero entries of column $l$ of $S$, so flux parameters with a single appearance split a cycle without creating new edges.

## Expansion

Solving for a flux parameter turns the corresponding equation into a linear one, at the price of substituting $k_l$ wherever else it appears; the proposition counts those places from the stoichiometry.

## Sources

- M. Rosenblatt, J. Timmer, D. Kaschek, "Customized steady-state constraints for parameter estimation in non-linear ordinary differential equation models", Frontiers in Cell and Developmental Biology (2016), Section 2, Proposition 3, <https://doi.org/10.3389/fcell.2016.00041>, PMCID PMC4863410.
