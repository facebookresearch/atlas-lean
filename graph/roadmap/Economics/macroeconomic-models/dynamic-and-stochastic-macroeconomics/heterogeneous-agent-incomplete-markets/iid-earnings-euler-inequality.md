# The Euler inequality for saving with i.i.d. earnings and no asset ceiling

Consider the [income-fluctuation problem](bewley-huggett-aiyagari-household-problem.md)
with a finite nonempty state set $S$, earnings $y:S\to(0,\infty)$, wage $w>0$,
discount factor $0<\beta<1$, gross return $R=1+r>0$ and borrowing floor
$\underline a\le 0$ satisfying $R\underline a+w\min_S y>\underline a$.
Let $u:(0,\infty)\to\mathbb R$ be continuously differentiable, strictly increasing
and strictly concave, with $u'(0+)=+\infty$ and $\lim_{c\to\infty}u'(c)=0$.

Fix any initial assets $a_0\ge\underline a$ and state $s_0\in S$. On the probability
space of income histories the states $s_1,s_2,\ldots$ are independent with common
law $\pi$, where $\pi(s)>0$ for every $s\in S$. Write $\mathcal F_t=\sigma(s_0,\ldots,s_t)$.
At each integer date $t\ge0$ both consumption $c_t$ and next assets $a_{t+1}$
are $\mathcal F_t$-measurable and satisfy

$$
c_t=R a_t+w y(s_t)-a_{t+1}>0,\qquad a_{t+1}\in[\underline a,\infty).
$$

Call such a plan an **integrable optimum** if it satisfies
$\mathbb E\sum_{t\ge0}\beta^t|u(c_t)|<\infty$ and maximizes
$\mathbb E\sum_{t\ge0}\beta^t u(c_t)$ among feasible plans satisfying this integrability condition.

For every integrable optimum, $M_t=u'(c_t)$ is integrable at each date and

$$
M_t\ge\beta R\,\mathbb E[M_{t+1}\mid\mathcal F_t]
\quad\text{almost surely},
$$

with equality on $\{a_{t+1}>\underline a\}$. At the floor only the weak inequality is asserted.

## Depends on

- [Bewley–Huggett–Aiyagari income-fluctuation problem](bewley-huggett-aiyagari-household-problem.md)
- [Independent random variables](../../../../Probability/foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independence/i-indep-fun.md)
- [Conditional expectation given a σ-field](../../../../Probability/foundations/conditional-expectation-and-conditioning/conditional-expectation/conditional-expectation-given-a-sigma-field/conditional-expectation.md)

## Proof depends on

- [Fermat's theorem at a local minimum](../../../../Analysis/real-functions/differential-calculus/local-extrema-and-the-second-derivative-test/fermat-s-theorem-at-a-local-minimum.md)

## Expansion

- One-sided optimality condition at the borrowing floor.
- Interior Euler equality with history-dependent successor consumption.

## Sources

The result is derived here. For the borrowing and return conventions:

- [S. Rao Aiyagari, *Uninsured Idiosyncratic Risk and Aggregate Saving* (The Quarterly Journal of Economics 109(3), 1994, §II.B, p. 669, footnote 20)][aiyagari1994uninsured] (not read; unverified).

[aiyagari1994uninsured]: https://doi.org/10.2307/2118417
