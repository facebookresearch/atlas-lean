# Precautionary saving and unbounded asset accumulation when β(1 + r) ≥ 1

In an income-fluctuation problem with non-degenerate i.i.d. labor income, $\lim_{c \to \infty} u'(c) = 0$, and $\beta (1 + r) \ge 1$, optimal marginal utility is a nonnegative supermartingale, forcing optimal assets to diverge almost surely and ruling out any finite-mean stationary asset distribution.

Consider a [Bewley–Huggett–Aiyagari household problem](bewley-huggett-aiyagari-household-problem.md) on the unbounded upper asset domain $[\underline{a}, \infty)$ with non-degenerate i.i.d. earnings: $\Pi(s, s') = \pi(s')$ for all $s, s' \in S$ with $\pi(s') > 0$, and $\min_s y(s) < \max_s y(s)$, utility satisfying $\lim_{c \to \infty} u'(c) = 0$, and gross return $R = 1 + r$ satisfying $\beta R \ge 1$.

**Theorem (Schechtman–Escudero 1977; Chamberlain–Wilson 2000).** Along the optimal consumption and asset path $\{(c_t, a_t)\}_{t=0}^{\infty}$ starting from any $(a_0, s_0)$:

1. Marginal utility satisfies $u'(c_t) \ge \beta R \mathbb{E}_t[u'(c_{t+1})]$ and hence $u'(c_t) \ge \mathbb{E}_t[u'(c_{t+1})]$, so $\{u'(c_t)\}_{t=0}^{\infty}$ is a nonnegative supermartingale and converges almost surely to a finite limit $M_\infty \ge 0$.
2. Because income is i.i.d. and non-degenerate, $M_\infty$ cannot be strictly positive, so $u'(c_t) \to 0$; combined with $\lim_{c \to \infty} u'(c) = 0$, this forces $c_t \to \infty$ and $a_t \to +\infty$ almost surely.
3. Consequently, no stationary probability distribution over $[\underline{a}, \infty) \times S$ exists whenever $\beta (1 + r) \ge 1$.

For households with such income, this martingale obstruction forces every stationary incomplete-markets equilibrium to satisfy $r^* < 1/\beta - 1$.

## Depends on

- [Bewley–Huggett–Aiyagari income-fluctuation problem](bewley-huggett-aiyagari-household-problem.md)
- [Optimal savings policy and borrowing-constrained Euler inequality](borrowing-constrained-euler-inequality-and-policy.md)

## Proof depends on

- [Bewley–Huggett–Aiyagari income-fluctuation problem](bewley-huggett-aiyagari-household-problem.md)
- [Optimal savings policy and borrowing-constrained Euler inequality](borrowing-constrained-euler-inequality-and-policy.md)
- [Supermartingale almost-sure convergence theorem](../../../../Probability/martingales/martingale-convergence-theorems/exists-ae-tendsto-of-neg-part-bdd.md)

## Expansion

Decomposing this theorem into self-contained steps requires:

- **Unbounded-domain optimal policy:** extending the income-fluctuation problem from $[\underline{a}, \bar{a}]$ to $[\underline{a}, \infty)$ so the stochastic Euler inequality holds globally without an artificial upper cap $\bar{a}$.
- **Exclusion of positive supermartingale limit:** proving that if $u'(c_t) \to M_\infty > 0$ on an event of positive probability, then $c_t$ converges to a finite limit while $y(s_t)$ keeps fluctuating by independence, contradicting the budget identity $a_{t+1} = R a_t + w y(s_t) - c_t$ and the lower bound $a_t \ge \underline{a}$.

## Sources

- Gary Chamberlain and Charles A. Wilson, "Optimal Intertemporal Consumption under Uncertainty", *Review of Economic Dynamics* 3(3):365–395, 2000, [doi:10.1006/redy.2000.0098](https://doi.org/10.1006/redy.2000.0098), Section 4 (stochastic-income consumption divergence when $\beta R \ge 1$, pp. 365–395).
- Jack Schechtman and Vera L. S. Escudero, "Some results on \"an income fluctuation problem\"", *Journal of Economic Theory* 16(2):151–166, 1977, [doi:10.1016/0022-0531(77)90003-5](https://doi.org/10.1016/0022-0531(77)90003-5), Section 3 (i.i.d.-income asset divergence, pp. 151–166).
- S. Rao Aiyagari, "Uninsured Idiosyncratic Risk and Aggregate Saving", *The Quarterly Journal of Economics* 109(3):659–684, 1994, [doi:10.2307/2118417](https://doi.org/10.2307/2118417), Section II.B (p. 669, footnote 20).
