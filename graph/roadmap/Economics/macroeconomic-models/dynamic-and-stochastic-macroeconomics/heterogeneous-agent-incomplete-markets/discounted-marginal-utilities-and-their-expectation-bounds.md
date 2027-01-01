# Discounted marginal utilities and their expectation bounds

Consider the [household problem with i.i.d. earnings](iid-earnings-euler-inequality.md)
under all its hypotheses. Fix a deterministic initial state $s_0$ and assets
$a_0$ at or above the borrowing floor. There is no asset ceiling. Future states
$s_1,s_2,\ldots$ are independent draws from a full-support law on a nonempty
finite set. Earnings may be constant.

Take any integrable optimum: a plan maximizing expected discounted utility
among feasible adapted plans with finite expected sum of discounted absolute
utilities. Let $u$ be the utility function, $\beta$ the discount factor, $R$ the
gross return and $q=\beta R\ge1$.
At each integer date $t\ge0$, write $\mathcal F_t=\sigma(s_0,\ldots,s_t)$ and
let $M_t=u'(c_t)$ be marginal utility at the household's positive consumption
$c_t$. Put $X_t=\beta^t R^t M_t=q^tM_t$. The initial value $M_0$ is deterministic.

Both $(M_t)$ and $(X_t)$ are nonnegative supermartingales for $(\mathcal F_t)$
with integrable terms. For every $t\ge0$, almost surely,

$$
\mathbb E[M_{t+1}\mid\mathcal F_t]\le q^{-1}M_t\le M_t,
\qquad \mathbb E[X_{t+1}\mid\mathcal F_t]\le X_t.
$$

Their expectations satisfy

$$
\mathbb E[X_t]=q^t\mathbb E[M_t]\le M_0,
\qquad \mathbb E[M_t]\le q^{-t}M_0.
$$

## Depends on

- [Integrable optima and the Euler inequality without an asset ceiling](iid-earnings-euler-inequality.md)
- [Supermartingales and adaptation](../../../../Probability/martingales/martingales-submartingales-and-supermartingales/martingale.md)
- [Conditional expectation given a σ-field](../../../../Probability/foundations/conditional-expectation-and-conditioning/conditional-expectation/conditional-expectation-given-a-sigma-field/conditional-expectation.md)
- [Expected value of a random variable](../../../../Probability/foundations/laws-of-random-variables-and-identical-distribut/expectation/expectation-random-variable.md)

## Proof depends on

- [Taking a known factor out of a conditional expectation](../../../../Probability/foundations/conditional-expectation-and-conditioning/conditional-expectation/conditional-expectation-given-a-sigma-field/cond-exp-mul-of-strongly-measurable-left.md)
- [Tower property of conditional expectation](../../../../Probability/foundations/conditional-expectation-and-conditioning/conditional-expectation/tower-property/tower-property.md)
- [Integrating a conditional expectation](../../../../Probability/foundations/conditional-expectation-and-conditioning/conditional-expectation/conditional-expectation-given-a-sigma-field/set-integral-cond-exp.md)

## Expansion

Distinguish the one-step Euler bound from the expectation estimates over all dates.

## Sources

The bounds, the scaled process result and the formulation for arbitrary integrable
optima including constant earnings are derived here. The following credits concern
only the supermartingale property of $M_t$ for non-degenerate i.i.d. earnings
and $q\ge1$:

- [Jack Schechtman and Vera L. S. Escudero, *Some results on “an income fluctuation problem”* (Journal of Economic Theory 16(2), 1977, §3, pp. 151–166)][schechtmanEscudero1977income] (not read; unverified).
- [Gary Chamberlain and Charles A. Wilson, *Optimal Intertemporal Consumption under Uncertainty* (Review of Economic Dynamics 3(3), 2000, §4, pp. 365–395)][chamberlainWilson2000consumption] (not read; unverified).

[schechtmanEscudero1977income]: https://doi.org/10.1016/0022-0531(77)90003-5
[chamberlainWilson2000consumption]: https://doi.org/10.1006/redy.2000.0098
