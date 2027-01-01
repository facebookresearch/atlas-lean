# Optimal consumption is a strictly increasing function of cash

Take the household and the hypotheses of the page [The household with patient discounting has a unique integrable optimum](attainment-of-the-household-optimum.md), with its value function $V:[d,\infty)\to\mathbb R$. For $x\ge d$ let $C(x)$ be the consumption at date $0$ of the integrable optimum from the cash $x$.

1. From every deterministic initial state the integrable optimum satisfies, at every date and on every income history,

    $$
    c_t=C(x_t),\qquad a_{t+1}=\underline a+x_t-C(x_t).
    $$

2. $V$ is strictly increasing and strictly concave.
3. $C:[d,\infty)\to(0,\infty)$ is continuous and strictly increasing, and $C(x)\le x$ for every $x\ge d$. In particular $C(x)>C(d)$ for $x>d$, also if the borrowing constraint binds at $d$.

## Depends on

- [Household with i.i.d. earnings and integrable optima](iid-earnings-euler-inequality.md)
- [Discounted utility tails of the household decay uniformly](uniform-decay-of-discounted-utility-tails.md), for the cash $x_t$
- [The household with patient discounting has a unique integrable optimum](attainment-of-the-household-optimum.md)

## Proof depends on

- [Ordered slopes of adjacent chords](../../../../Analysis/convex-analysis-and-variations/convex-functions/secant-slopes-of-convex-functions/ordered-slopes-of-adjacent-chords.md), for the one-sided slopes of the value of savings, compared through an interior point

## Expansion

Compare the statement with the properties of the optimal policy in the cited article.

## Related results

- [Optimal savings policy and borrowing-constrained Euler inequality](borrowing-constrained-euler-inequality-and-policy.md): the policy for two earnings states and utility with constant relative risk aversion.

## Sources

- Jack Schechtman and Vera L. S. Escudero, *Some results on “an income fluctuation problem”*, Journal of Economic Theory 16(2), 1977, §3, pp. 151–166, <https://doi.org/10.1016/0022-0531(77)90003-5> (not read; unverified): background, for the income-fluctuation model.
- The statement in this form and its proof are derived here.
