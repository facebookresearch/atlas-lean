# Existence of search-and-bargaining equilibria from any initial mass distribution

In the over-the-counter market model, with [investor-type mass dynamics](investor-type-masses.md), Nash-bargained prices $P = (1 - q)(V_{lo} - V_{ln}) + q(V_{ho} - V_{hn})$, $A = z(V_{ho} - V_{hn}) + (1 - z)M$, $B = z(V_{lo} - V_{ln}) + (1 - z)M$ and interdealer price $M$ equal to the reservation value of the long side of the market ($M = V_{ho} - V_{hn}$ if $\mu_{lo} < \mu_{hn}$, $M = V_{lo} - V_{ln}$ if $\mu_{lo} > \mu_{hn}$, and $M = \tilde q (V_{ho} - V_{hn}) + (1 - \tilde q)(V_{lo} - V_{ln})$ for a fixed $\tilde q \in [0, 1]$ if $\mu_{lo} = \mu_{hn}$), an *equilibrium* is a process $(P, A, B, \mu, V)$ such that $\mu$ solves the mass dynamics, the prices are as above, $V$ consists of the investors' value functions and solves the Hamilton–Jacobi–Bellman equations of the investors' problems, and $V_{lo} - V_{ln} \le V_{ho} - V_{hn}$. For every initial mass distribution $\mu(0) \in [0, 1]^4$ satisfying the two conservation constraints there is an equilibrium, and the equilibrium trading strategies are individually optimal. When $\lambda_u > 0$ and $\lambda_d > 0$, there is exactly one [steady-state](steady-state-investor-type-masses.md) equilibrium, for every $\lambda, \rho \ge 0$ and $s \in [0, 1]$.

## Depends on

- [Investor-type masses in an over-the-counter market with search](investor-type-masses.md)
- [Steady-state investor-type masses](steady-state-investor-type-masses.md)

## Proof depends on

- [Existence and uniqueness of the steady-state search-and-bargaining equilibrium when high-type investors outnumber the supply](steady-state-search-and-bargaining-equilibrium.md)
- [Over-the-counter steady state and fast-search limits with a large asset supply](over-the-counter-steady-state-with-large-asset-supply.md)
- [Steady-state reservation values and prices in the over-the-counter market](steady-state-reservation-values-and-prices.md)
- [Convergence of the investor-type masses to the steady state](convergence-of-investor-type-masses-to-the-steady-state.md)
- [Exact law of large numbers](../../../../../Probability/laws-of-large-numbers/exact-law-of-large-numbers-on-fubini-extensions/ae-integral-mul-eq.md)
- [A continuum of agents with deterministic type masses and meeting flows](continuous-time-random-matching.md) (the population construction, subject to identifying the meeting rates)
- [Bellman inequalities for a single bilateral trade](trade-at-bargained-prices.md) (the comparison at an individual meeting)

## Expansion

A proof must establish: the Hamilton–Jacobi–Bellman equations, derived from the recursive value equations (A.4) at the next type change or meeting (in the equation for $V_{hn}$ the meeting term with investors is $2\lambda\mu_{lo}(V_{ho} - V_{hn} - P)$, as in (A.5), where (10) as printed has $\mu_{ho}$); individual optimality, through the Bellman inequalities at the prices $P$, $A$, $B$ and a verification theorem for the stochastic control problem; the steady-state case outside the steady-state equilibrium page (that is, $s \ge \lambda_u/(\lambda_u + \lambda_d)$, the market without marketmakers $\rho = 0$, $\lambda = 0$ or $s = 0$) through the reduced linear system (A.7) with general $\tilde q$, together with the determination of the four values from the two reservation values; and, for a non-stationary initial distribution, a bounded solution of the time-dependent Hamilton–Jacobi–Bellman system with $V_{lo} - V_{ln} \le V_{ho} - V_{hn}$ and prices satisfying the source's transversality condition (footnote 14), which the source's proof of Theorem 2 does not carry out (it treats the steady state). It must also construct the probability space carrying the agents' type processes, on which the exact law of large numbers makes the cross-sectional type distribution equal to $\mu$ (the source cites Theorem C of Sun's working paper for it). Until these are in place, this page is not ready. The hypothesis $\lambda_u, \lambda_d > 0$ in the steady-state claim is this page's: the source states no sign condition on the intensities, and $\lambda_u/(\lambda_u + \lambda_d)$ needs $\lambda_u + \lambda_d > 0$.

In particular, the following links between the prerequisites and the equilibrium remain to be established:

- **Meetings and execution.** For direct search, specify the [finite-type matching rates](finite-type-matching-rates.md) and the type changes on trade. Check balance, continuity of individual rates and Lipschitz continuity of aggregate rates on the entire simplex, and recover the four investor flows and both conservation constraints. For marketmaker trades, specify rationing, including when a trading side has zero mass. Verify the matching hypotheses for that mechanism or give a separate construction.
- **Values and equilibrium.** Specify feasible strategies and the discounted trading objective. Justify the price and execution rules, including ties, before applying the single-trade comparison to $P$, $A$ and $B$. Formulate the recursion at the next event, obtain both the stationary and time-dependent Bellman systems, and settle what is required when the long side changes. Verify optimality over the full horizon and the equilibrium conditions, not just optimality at one meeting.

## Sources

- D. Duffie, N. Gârleanu and L. H. Pedersen, "Over-the-counter markets", *Econometrica* 73(6):1815–1847, 2005, <https://doi.org/10.1111/j.1468-0262.2005.00639.x>, authors' copy: <https://people.stern.nyu.edu/lpederse/papers/DGP_OTC.pdf>: Section 1 (the model), pp. 1818–1820; Section 2, footnote 13 (the construction of the probability space), the value function (7)–(9) with footnote 14, the equations (10), the prices (11)–(13), the interdealer price, the definition of an equilibrium and Theorem 2, pp. 1822–1824; Appendix, the proof of Theorem 2, equations (A.4)–(A.8), pp. 1837–1840.
- Y. Sun, "The exact law of large numbers via Fubini extension and characterization of insurable risks", *Journal of Economic Theory* 126, 2006, <https://doi.org/10.1016/j.jet.2004.10.005> (not read; unverified): the construction of the probability space and agent space carrying the agents' type processes, which the source cites as Theorem C of the 2000 working paper version.
