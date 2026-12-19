# Andrews-Ploberger optimal tests with nuisance parameter only under the alternative

When a nuisance parameter such as a break date is identified only under the alternative, exponential averages of the LM, Wald or LR statistic over that parameter maximize weighted average power against local alternatives.

**Setting.** Test $H_0:\beta=0$ in a model where a nuisance parameter $\pi\in\Pi$ appears only when $\beta\neq 0$, for example a break fraction in a trimmed set. Let $LM_T(\pi)$ be the LM statistic for fixed $\pi$, $J$ a weight on $\Pi$, and consider local alternatives $\beta=b/\sqrt{T}$ with $b$ weighted by a mean-zero normal law whose covariance is $c$ times the inverse information at $\pi$, $c>0$.

**Theorem (Andrews and Ploberger 1994).** Under the regularity conditions of the paper, the test that rejects for large

$$
\operatorname{Exp\text{-}LM}_T=(1+c)^{-p/2}\int_\Pi\exp\Big(\frac12\frac{c}{1+c}LM_T(\pi)\Big)\,dJ(\pi)
$$

is asymptotically optimal: it maximizes asymptotic weighted average power over the weighted local alternatives among tests of the same asymptotic level. The same holds with $W_T$ or $LR_T$ in place of $LM_T$. As $c\to 0$ the optimal test is the average statistic $\int LM_T\,dJ$ (very local alternatives), and as $c\to\infty$ it is $\log\int\exp(\tfrac12LM_T)\,dJ$ (distant alternatives). In the structural-change case the null limits are the corresponding functionals of the tied-down Bessel process.

## Depends on

- [Linear regression with unknown structural break dates](structural-break-regression-model.md)

## Proof depends on

- [Andrews sup-Wald test for a break at an unknown date](andrews-sup-wald-break-test.md)

## Expansion

- Use local asymptotic normality to reduce to a limit experiment indexed by $(b,\pi)$.
- Integrate the likelihood ratio over the normal weight on $b$ in closed form, yielding the exponential average, and apply the Neyman-Pearson lemma in the limit.
- Derive null limits from the process convergence used for the sup-Wald test.

## Sources

- D. W. K. Andrews and W. Ploberger (1994), Optimal tests when a nuisance parameter is present only under the alternative, Econometrica 62(6), 1383-1414.
- Related record (later changepoint application, Journal of Econometrics, 1996): [Optimal changepoint tests for normal linear regression](https://doi.org/10.1016/0304-4076(94)01682-8).
