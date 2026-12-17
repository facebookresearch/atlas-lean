# Binomial series of $1/(1-x)^a$ on the unit disc

For every $a\in\mathbb C$, the function $x\mapsto 1/(1-x)^a$, where $(1-x)^a=\exp(a\operatorname{Log}(1-x))$ with the principal logarithm, is given on the open unit disc $|x|<1$ by the power series $\sum_{n\ge0}\binom{a+n-1}{n}x^n$ centred at $0$, where $\binom{r}{n}=r(r-1)\cdots(r-n+1)/n!$ for complex $r$.

## Sources

- Mathlib, [`Complex.one_div_one_sub_cpow_hasFPowerSeriesOnBall_zero`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Analytic/Binomial.lean#L154 "Complex.one_div_one_sub_cpow_hasFPowerSeriesOnBall_zero").
