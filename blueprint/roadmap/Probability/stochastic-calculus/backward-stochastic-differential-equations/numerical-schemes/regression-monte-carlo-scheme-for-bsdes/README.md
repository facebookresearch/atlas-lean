# Regression-based Monte Carlo scheme for BSDEs

Gobet, Lemor and Warin solve a decoupled forward–backward equation numerically by going backward on an equidistant time grid
and, at each date, replacing the conditional expectations of the time-discretized equation by least-squares regressions on
finite function bases, computed from one set of simulated paths and a few Picard iterations, with truncations for stability.

## Idea

In the time-discretized equation, $(Y_{t_k}, Z_{t_k})$ are conditional expectations given $\mathcal F_{t_k}$; the scheme replaces them by
least-squares regressions on basis functions of a Markov state, with expectations replaced by averages over $M$ simulated paths.
Reusing the same paths at all dates makes the method cheap but correlates the regression operators; the convergence analysis is in
the source (see Sources).

## Statements

- [Regression-based Monte Carlo scheme](regression-monte-carlo-scheme.md)

## Sources

- E. Gobet, J.-P. Lemor and X. Warin, "A regression-based Monte Carlo method to solve backward stochastic differential equations", *The Annals of Applied Probability* 15(3):2172–2202, 2005, <https://doi.org/10.1214/105051605000000412>, Section 2.
