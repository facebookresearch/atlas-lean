# If A = 0, optimal isolation is constantly maximal

This page is about the optimal isolation strategy in an SIR model with an Erlang-distributed infectious period in the special case where isolation effort has no cost. It asks what the optimal isolation rate is when only the epidemic size is minimized.

Consider the [optimal isolation problem for the SIR model with Erlang infectious period](erlang-sir-isolation-control-problem.md). The infected compartment is split into $n \ge 1$ stages. $S$ is the number of susceptible units, and $Y_k$ is the cumulative number of infected units in the first $k$ stages, so $Y_n$ is the total number of infected units. $\beta > 0$ is the transmission rate. The state is $x = (S, Y_1, \dots, Y_n)$, and the control $u(t) \in [0, u_{\max}]$ is the isolation rate of infected units, where $u_{\max} > 0$ is the maximal isolation rate. The cost is $J = \int_0^T (A u + \beta S Y_n)\, dt$. Here $A \ge 0$ is the ratio between the cost per time unit of isolation effort and the cost of one new infection, and $\int_0^T \beta S Y_n\, dt$ is the epidemic size. The terminal time $T$ is free: it is the disease extinction time, the first time at which $Y_n(T) = \varepsilon$, for a fixed constant $\varepsilon$ with $0 < \varepsilon < 1$ and $\varepsilon < Y_n(0)$. An optimal control $u^*$ is an admissible control that minimizes $J$.

**Theorem.** If $A = 0$, that is, only the epidemic size is minimized, then $u^* \equiv u_{\max}$ on $[0, T]$.

## Depends on

- [Optimal isolation problem for the SIR model with Erlang infectious period](erlang-sir-isolation-control-problem.md)
- [Bang-bang optimal isolation, at most two switches](bang-bang-optimal-isolation-at-most-two-switches.md)

## Proof depends on

- [Optimal isolation problem for the SIR model with Erlang infectious period](erlang-sir-isolation-control-problem.md)
- [Bang-bang optimal isolation, at most two switches](bang-bang-optimal-isolation-at-most-two-switches.md)

## Sources

- L. Bolzoni, R. Della Marca and M. Groppi, On the optimal control of SIR model with Erlang-distributed infectious period: isolation strategies, *J. Math. Biol.* 83 (2021), article 36, <https://doi.org/10.1007/s00285-021-01668-1>, PMCID PMC8456197. Sect. 2, Eqs. (2), (4)–(5), (7); Corollary 3.
