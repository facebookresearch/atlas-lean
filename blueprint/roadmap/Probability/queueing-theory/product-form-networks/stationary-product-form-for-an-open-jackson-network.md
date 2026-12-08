# Product-form stationary distribution of an open Jackson network

In an open Jackson network with single servers, let $\Lambda$ be the unique solution of the traffic equations. Suppose $\rho_i=\Lambda_i/\mu_i<1$ for every station $i$. The queue-length chain has a unique stationary distribution, the Jackson product law

$$
\pi(n)=\prod_{i=1}^N (1-\rho_i)\rho_i^{n_i}
\qquad(n\in\mathbb Z_{\ge0}^N).
$$

In particular, under this law the counts at a fixed time are independent, with station $i$ having geometric mass $(1-\rho_i)\rho_i^k$ at $k\in\mathbb Z_{\ge0}$. This is independence across stations at a fixed time, not a claim that the queue-length processes are independent.

## Depends on

- [Queue-length chain of an open Jackson network](open-jackson-queue-length-chain.md)
- [Unique traffic solution for an open Jackson network](open-jackson-traffic-solution.md)
- [Product weights for an open Jackson network](open-jackson-product-weights.md)

## Proof depends on

- [Normalization of the geometric law](../../distributions/discrete/geometric-distribution/has-sum-geometric-trials-pmf.md): each marginal is the trial law shifted down by one.
- [Partial balance of the open Jackson product weights](open-jackson-partial-balance.md): the balances grouped by station and by the exterior sum to the global balance equations.
- [Invariant laws and positive recurrence for countable continuous-time chains](../../markov-chains/finite-continuous-time-markov-chains/finite-continuous-time-markov-chains-as-path-pro/positive-recurrence-and-invariance-for-countable-ctmcs.md): global balance gives stationarity and uniqueness for the irreducible, non-explosive chain.

## Expansion

Link the normalization of the finite product on the countable product state space and the passage from the grouped balances to the global balance equations.

## Sources

- F. P. Kelly, *Reversibility and Stochastic Networks*, Wiley (1979), [author's copy, §2.4, pp. 48–50 and 54, Theorem 2.4, equation (2.10), and “Optimal allocation of effort”](https://www.statslab.cam.ac.uk/~fpk1/BOOKS/book/ch2.pdf): routing assumptions, product form, fixed-time independence and the single-server stability inequalities and marginal formula. For the global balance criterion and uniqueness, see [§1.1, pp. 2–3, equation (1.3)](https://www.statslab.cam.ac.uk/~fpk1/BOOKS/book/ch1.pdf).
- H. Daduna, [*Stochastic Networks with Product Form Equilibrium*](https://doi.org/10.1016/S0169-7161(01)19013-9), *Handbook of Statistics* 19 (2001), Theorem 2.6 and Remark 2.7, pp. 313–314: the stationary product law and the fixed-time meaning of independence, specialized here to one server per station.
- O. J. Boxma, [*Stochastic Performance Modelling*](https://www.win.tue.nl/~iadan/2WB60/lecturenotes.pdf), Eindhoven University of Technology lecture notes (January 5, 2017), §§7.2 and 7.5, equations (7.9)–(7.10), for the original blueprint's queueing notation and statement.
