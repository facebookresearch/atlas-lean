# Acyclic steady-state graph: nonnegative solution

This page is about the graph that records which states appear in the steady-state expression of each state of an ODE reaction model. It asks which structure of that graph lets one solve all steady-state equations explicitly with nonnegative values.

**Setting.** Consider an ODE model $\dot x = S\,F(x, p)$ with states $x \in \mathbb R^N_{\ge 0}$, parameters $p$ (the flux parameters and the additional parameters together), stoichiometry matrix $S \in \mathbb Z^{N \times R}$ and flux vector $F$, where each flux is $F_l = k_l\,G_l(x, q)$ with a flux parameter $k_l > 0$, additional parameters $q$ and $G_l \ge 0$. Assume every out-flux of a state $x_i$ is at least linear in $x_i$, so the steady-state equation of $x_i$ can be written

$$0 = \sum \mathrm{in}_i - x_i \sum \mathrm{out}_i, \qquad\text{that is}\qquad x_i = \frac{\sum \mathrm{in}_i}{\sum \mathrm{out}_i}, \tag{$*$}$$

with nonnegative functions $\mathrm{in}_i, \mathrm{out}_i$ of the states and parameters and $\sum\mathrm{out}_i > 0$.

- A **head** of $x_i$ is a state that occurs on the right-hand side of $(*)$; $h(x_i)$ is the set of heads ($x_i$ itself may belong to it, when $(*)$ is nonlinear in $x_i$).
- The **steady-state graph** has the states as nodes and an edge $x_j \to x_i$ whenever $x_j \in h(x_i)$; a self-loop marks an equation nonlinear in $x_i$. The graph is **tree-like** if it has no directed cycles, self-loops included.

**Proposition.** If the steady-state graph is tree-like, explicit nonnegative steady-state expressions are obtained for all states.

## Expansion

A finite acyclic digraph has a node without incoming edges, a state with no heads; [Nonnegative heads fix a nonnegative steady state](nonnegative-heads-fix-a-nonnegative-steady-state.md) fixes it, and deleting it leaves an acyclic graph, so back-substitution in a topological order fixes all $N$ states with nonnegative values because sums, products and quotients of nonnegative quantities stay nonnegative. Nonlinear equations or feedback create cycles, which is exactly where polynomial equations of higher degree arise.

## Sources

- M. Rosenblatt, J. Timmer, D. Kaschek, "Customized steady-state constraints for parameter estimation in non-linear ordinary differential equation models", Frontiers in Cell and Developmental Biology (2016), Section 2, Proposition 2 and its proof, <https://doi.org/10.3389/fcell.2016.00041>, PMCID PMC4863410.
