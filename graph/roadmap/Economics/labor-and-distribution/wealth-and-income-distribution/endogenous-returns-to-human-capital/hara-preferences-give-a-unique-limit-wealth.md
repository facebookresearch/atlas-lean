
# HARA preferences give a unique limit wealth

In the [economy with bequests and occupational choice](competitive-equilibrium-with-occupational-choice.md), suppose that $U$ and $W$ have the same hyperbolic absolute risk aversion,

$$-\frac{U''(c)}{U'(c)} = -\frac{W''(c)}{W'(c)} = \frac{1}{\alpha + \beta c} \qquad (c > 0),$$

with $(\alpha, \beta) \ge 0$, not both zero. Then condition [UN] holds for every $w > 0$ and $r > -1$, except when $\delta (1 + r) = \theta = 1$.

## Depends on

- [Competitive equilibrium with occupational choice](competitive-equilibrium-with-occupational-choice.md)
- [Occupational-choice economy and steady state](occupational-choice-economy-and-steady-state.md)
- [Equivalent representation of steady-state wages](equivalent-representation-of-steady-state-wages.md)
- [Benchmark bequest problem and limit wealth](benchmark-bequest-problem-and-limit-wealth.md)
- [Average return to occupational investment](average-return-to-occupational-investment.md)

## Proof depends on

The proof is not yet broken down into graph pages; see Expansion.

## Expansion

The proof is not yet broken down into graph pages; it needs:

- the source's Lemmas 3 and 4 for the benchmark problem: the value function is concave and differentiable with $V'(y) = U'(y - b)$, and, when $\max\{y', y\} > w$, the sign of $y' - y$ is that of

    $$\delta(1 + r)(1 - \theta) W'(y) - [1 - \delta(1 + r)\theta]\, U'((r y + w)/(1 + r))$$

    (proof obligation);

- if $\delta (1 + r) \theta > 1$, or $\delta(1 + r)\theta = 1$ and $\theta < 1$, that expression is positive for all $y$, so the limit is $\infty$ from every $y$ (proof obligation);
- if $\delta (1 + r) \theta < 1$, uniqueness follows once $U'((r y + w)/(1 + r))/W'(y)$ is increasing in $y$; differentiating, this holds when the common absolute risk aversion $1/(\alpha + \beta c)$ satisfies the comparison of the source's (16) and the inequality after it, which the HARA form gives (proof obligation).

## Sources
- D. Mookherjee and D. Ray, "Inequality and markets: some implications of occupational diversity", *American Economic Journal: Microeconomics* 2(4):38–76, 2010, <https://doi.org/10.1257/mic.2.4.38> (version read: the typeset journal article): Section II.B, Observation 1, and its proof in the Appendix, which uses the benchmark Lemmas 3 and 4 whose proofs the source omits as straightforward.
