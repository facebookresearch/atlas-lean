# Supermartingale convergence of optimal marginal utility

In the [household problem with i.i.d. earnings](iid-earnings-euler-inequality.md),
fix any deterministic initial state and any integrable optimum. Let $q=\beta R\ge1$,
$M_t=u'(c_t)$ and $\mathcal F_t=\sigma(s_0,\ldots,s_t)$.

Both $(M_t)_{t\ge0}$ and $(q^tM_t)_{t\ge0}$ are nonnegative supermartingales
for $(\mathcal F_t)_{t\ge0}$, with integrable terms. In particular,

$$
\mathbb E[M_{t+1}\mid\mathcal F_t]\le q^{-1}M_t\le M_t
\quad\text{almost surely},\qquad
\mathbb E M_t\le q^{-t}M_0.
$$

There is a finite nonnegative integrable random variable $L$ with $q^t M_t\to L$
almost surely. For $q=1$ this gives almost sure convergence of $M_t$ to $L$.
For $q>1$, $M_t\to0$ both almost surely and in $L^1$. These conclusions do not
require earnings to take more than one value.

## Depends on

- [Integrable optima and the Euler inequality](iid-earnings-euler-inequality.md)
- [Martingales, submartingales and supermartingales](../../../../Probability/martingales/martingales-submartingales-and-supermartingales/martingale.md)

## Proof depends on

- [Supermartingale almost-sure convergence theorem](../../../../Probability/martingales/martingale-convergence-theorems/exists-ae-tendsto-of-neg-part-bdd.md)
- [Geometric series](../../../../Analysis/sequences-and-series/convergence/limits-of-specific-sequences-and-partial-sums/geometric-series-convergence.md)

## Expansion

- Conditional expectation bounds for $M_t$ and $q^tM_t$.
- Unconditional expectation bounds for both processes.
- Almost sure convergence of $q^tM_t$ to a finite limit.
- Almost sure and $L^1$ convergence of $M_t$ to zero for $q>1$.

## Sources

For the nonnegative supermartingale property and almost sure convergence of
$M_t$ with non-degenerate i.i.d. earnings and $q\ge1$:

- [Jack Schechtman and Vera L. S. Escudero, *Some results on “an income fluctuation problem”* (Journal of Economic Theory 16(2), 1977, §3, pp. 151–166)][schechtmanEscudero1977income] (not read; unverified).
- [Gary Chamberlain and Charles A. Wilson, *Optimal Intertemporal Consumption under Uncertainty* (Review of Economic Dynamics 3(3), 2000, §4, pp. 365–395)][chamberlainWilson2000consumption] (not read; unverified).

The formulation for integrable optima allowing constant earnings, the results
for $q^tM_t$, the expectation bound and the $L^1$ limit for $q>1$ are derived here.

[schechtmanEscudero1977income]: https://doi.org/10.1016/0022-0531(77)90003-5
[chamberlainWilson2000consumption]: https://doi.org/10.1006/redy.2000.0098
