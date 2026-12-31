# A strictly increasing consumption policy on an unbounded asset domain

Take the [household with i.i.d. earnings](iid-earnings-euler-inequality.md), including
strict feasibility at the borrowing floor, strict concavity and both marginal
utility limits. Suppose $\beta R=1$, or suppose $\beta R>1$ and, for every $K>0$,

$$
\sum_{t\ge0}\beta^t\max\{u(KR^t),0\}<\infty.
$$

Write $z(s)=(R-1)\underline a+w y(s)$, $d=\min_S z>0$ and
$x_t=R(a_t-\underline a)+z(s_t)$ for cash available after reserving the borrowing floor.

From every deterministic initial state there is a unique integrable optimum
(up to almost sure equality). A single continuous, strictly increasing function
$C:[d,\infty)\to(0,\infty)$ gives these optima at every date:

$$
c_t=C(x_t),\qquad a_{t+1}=\underline a+x_t-C(x_t).
$$

For every $x\ge d$, $C(x)\le x$, and $\lim_{x\to\infty}C(x)=+\infty$.

## Depends on

- [Household with i.i.d. earnings and integrable optima](iid-earnings-euler-inequality.md)

## Proof depends on

- [Discounted utility tails of the household decay uniformly](uniform-decay-of-discounted-utility-tails.md)
- [The household with patient discounting has a unique integrable optimum](attainment-of-the-household-optimum.md), for the existence and the uniqueness
- [Optimal consumption is a strictly increasing function of cash](strictly-increasing-consumption-in-cash.md), for the policy
- [Bolzano–Weierstrass](../../../../Analysis/sequences-and-series/limits-of-real-sequences/bolzano-weierstrass.md)
- [Geometric series](../../../../Analysis/sequences-and-series/convergence/limits-of-specific-sequences-and-partial-sums/geometric-series-convergence.md)
- [First-order condition for convexity](../../../../Analysis/convex-analysis-and-variations/optimality-conditions-duality-and-subdifferentials/first-order-conditions-for-convexity/add-fderiv-le-of-convex-on.md)
- [Ordered slopes of adjacent chords](../../../../Analysis/convex-analysis-and-variations/convex-functions/secant-slopes-of-convex-functions/ordered-slopes-of-adjacent-chords.md)

## Expansion

The steps of the proof have pages, listed above: the tail bounds in both cases, the attainment of the optimum and the strictly increasing policy. It remains to compare the statement with the cited article.

## Sources

The result is derived here. For the income-fluctuation model:

- [Jack Schechtman and Vera L. S. Escudero, *Some results on “an income fluctuation problem”* (Journal of Economic Theory 16(2), 1977, §3, pp. 151–166)][schechtmanEscudero1977income] (not read; unverified).

[schechtmanEscudero1977income]: https://doi.org/10.1016/0022-0531(77)90003-5
