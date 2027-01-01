# Limits of scaled and unscaled marginal utility

Use the [household problem with i.i.d. earnings and no asset ceiling](iid-earnings-euler-inequality.md)
with all its hypotheses. Fix any deterministic initial state $s_0$ and assets
$a_0$ at or above the borrowing floor. Future states are independent draws
from a full-support law on a nonempty finite set. Earnings may be constant,
even with just one state.

Consider any plan maximizing expected discounted utility among feasible
adapted plans with finite expected sum of discounted absolute utilities.
Let $u$ be utility, $c_t>0$ consumption at integer date $t\ge0$, $\beta$ the
discount factor and $R$ the gross return. Suppose $q=\beta R\ge1$ and write
$M_t=u'(c_t)$.

There is a finite nonnegative integrable random variable $L$ such that

$$
q^t M_t\longrightarrow L\quad\text{almost surely as }t\to\infty.
$$

For $q=1$ this is almost sure convergence of $M_t$ to $L$. For $q>1$ the
unscaled marginal utility tends to zero almost surely and in $L^1$:

$$
M_t\longrightarrow 0\quad\text{almost surely},\qquad
\mathbb E[|M_t|]\longrightarrow 0.
$$

No $L^1$ convergence of the scaled sequence is asserted.

## Depends on

- [Household with i.i.d. earnings and integrable optima](iid-earnings-euler-inequality.md)
- [Expected value of a random variable](../../../../Probability/foundations/laws-of-random-variables-and-identical-distribut/expectation/expectation-random-variable.md)
- [The space of integrable functions](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md) with $p=1$

## Proof depends on

- [Discounted marginal utilities and their expectation bounds](discounted-marginal-utilities-and-their-expectation-bounds.md)
- [Supermartingale almost-sure convergence theorem](../../../../Probability/martingales/martingale-convergence-theorems/exists-ae-tendsto-of-neg-part-bdd.md)
- [Fatou's lemma](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/fatou-s-lemma/fatou-lemma.md)
- [Powers of a real number of absolute value less than one](../../../../Analysis/sequences-and-series/convergence/limits-of-specific-sequences-and-partial-sums/geometric-sequence-limit.md)
- [Boundedness of a convergent sequence](../../../../Analysis/sequences-and-series/limits-of-real-sequences/convergent-bounded.md)
- [Squeeze theorem](../../../../Analysis/sequences-and-series/limits-of-real-sequences/squeeze.md)

## Expansion

Separate the almost sure limit of the scaled sequence from the two modes of
convergence of the unscaled sequence when $q>1$.

## Sources

The scaled limit, the extension to integrable optima with possibly constant
earnings and the $L^1$ conclusion for $q>1$ are derived here. The following
credits concern only almost sure convergence of $M_t$ with non-degenerate
i.i.d. earnings and $q\ge1$:

- [Jack Schechtman and Vera L. S. Escudero, *Some results on “an income fluctuation problem”* (Journal of Economic Theory 16(2), 1977, §3, pp. 151–166)][schechtmanEscudero1977income] (not read; unverified).
- [Gary Chamberlain and Charles A. Wilson, *Optimal Intertemporal Consumption under Uncertainty* (Review of Economic Dynamics 3(3), 2000, §4, pp. 365–395)][chamberlainWilson2000consumption] (not read; unverified).

[schechtmanEscudero1977income]: https://doi.org/10.1016/0022-0531(77)90003-5
[chamberlainWilson2000consumption]: https://doi.org/10.1006/redy.2000.0098
