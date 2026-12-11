# Existence of search-and-bargaining equilibria in the over-the-counter market

In the over-the-counter market model, with [investor-type mass dynamics](investor-type-mass-dynamics.md), Nash-bargained prices $P = (1 - q)(V_{lo} - V_{ln}) + q(V_{ho} - V_{hn})$, $A = z(V_{ho} - V_{hn}) + (1 - z)M$, $B = z(V_{lo} - V_{ln}) + (1 - z)M$ and interdealer price $M$ equal to the reservation value of the long side of the market, an *equilibrium* is a process $(P, A, B, \mu, V)$ such that $\mu$ solves the mass dynamics, the prices are as above, $V$ solves the Hamilton–Jacobi–Bellman equations of the investors' problems, and $V_{lo} - V_{ln} \le V_{ho} - V_{hn}$. For every initial mass distribution $\mu(0)$ there is an equilibrium, the equilibrium trading strategies are individually optimal, and there is exactly one steady-state equilibrium, whose prices under $s < \lambda_u/(\lambda_u + \lambda_d)$ are those of the [steady-state price page](steady-state-reservation-values-and-prices.md).

## Depends on

- [Investor-type masses in an over-the-counter market with search](investor-type-mass-dynamics.md)
- [Steady-state reservation values and prices in the over-the-counter market](steady-state-reservation-values-and-prices.md)

## Proof depends on

- [Steady-state reservation values and prices in the over-the-counter market](steady-state-reservation-values-and-prices.md)
- [Convergence of the investor-type masses to the steady state](convergence-of-investor-type-masses-to-the-steady-state.md)

## Expansion

A proof must establish: the HJB equations, derived from the recursive value equations (A.4) at the next type change or meeting; the solution of the steady-state equations; individual optimality through a verification theorem for the stochastic control problem; the existence of an equilibrium for a non-stationary initial distribution, which needs a bounded solution of the time-dependent HJB system with $V_{lo} - V_{ln} \le V_{ho} - V_{hn}$; and the construction of the probability space carrying the agents' type processes (Sun 2000). Until these are in place, this page is not ready.

## Sources

- D. Duffie, N. Gârleanu and L. H. Pedersen, "Over-the-counter markets", *Econometrica* 73(6):1815–1847, 2005, <https://doi.org/10.1111/j.1468-0262.2005.00639.x>, read from an author-hosted copy in the journal layout: Section 1 (the model and the value function (7)–(9)), Section 2 (equations (10)–(13), the definition of equilibrium and Theorem 2); Appendix, the proof of Theorem 2.
