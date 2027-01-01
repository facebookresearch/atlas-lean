# The household with patient discounting has a unique integrable optimum

Take the household and the notation $z$, $d$, $x_t$ of the page [Discounted utility tails of the household decay uniformly](uniform-decay-of-discounted-utility-tails.md), and suppose that $\beta R=1$, or that $\beta R>1$ and $\sum_{t\ge0}\beta^t\max\{u(KR^t),0\}<\infty$ for every $K>0$. Fix a deterministic initial state with the cash $x_0\ge d$.

1. The supremum of $\mathbb E\sum_{t\ge0}\beta^tu(c_t)$ over the feasible plans with $\mathbb E\sum_{t\ge0}\beta^t|u(c_t)|<\infty$ is finite. It depends on the initial state only through $x_0$; call it $V(x_0)$.
2. There is an integrable optimum, and it is unique up to almost sure equality. Its consumption is strictly positive at every date and on every income history.
3. The function $V:[d,\infty)\to\mathbb R$ is concave and continuous. Regard the optimal consumption at date $t$ from the cash $x_0$ as a function of $x_0$ and of the later states $(s_1,\dots,s_t)$. For fixed $(s_1,\dots,s_t)$ it is a continuous function of $x_0\in[d,\infty)$.

## Depends on

- [Household with i.i.d. earnings and integrable optima](iid-earnings-euler-inequality.md)
- [Discounted utility tails of the household decay uniformly](uniform-decay-of-discounted-utility-tails.md)

## Proof depends on

- [Bolzano–Weierstrass](../../../../Analysis/sequences-and-series/limits-of-real-sequences/bolzano-weierstrass.md), with a diagonal argument over the countably many income histories, for the existence, the upper semicontinuity of $V$ and the convergence of the optima
- [Continuity on an open convex domain](../../../../Analysis/convex-analysis-and-variations/convex-functions/continuity-of-convex-functions/continuity-on-an-open-convex-domain.md), for $-V$ on $(d,\infty)$
- [Discounted utility tails of the household decay uniformly](uniform-decay-of-discounted-utility-tails.md)

## Expansion

Compare the statement with the existence results for the income-fluctuation problem in the cited article.

## Sources

- Jack Schechtman and Vera L. S. Escudero, *Some results on “an income fluctuation problem”*, Journal of Economic Theory 16(2), 1977, §3, pp. 151–166, <https://doi.org/10.1016/0022-0531(77)90003-5> (not read; unverified): background, for the income-fluctuation model.
- The statement in this form and its proof are derived here.
