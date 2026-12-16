# Logarithm to a base

For real numbers $b$ and $x$, the logarithm of $x$ to the base $b$ is

$$\log_b x = \frac{\log x}{\log b},$$

with the [real logarithm](log.md), so that $\log 0 = 0$ and $\log x = \log \lvert x \rvert$ for $x \ne 0$, and with
division by $0$ giving $0$: $\log_b x = 0$ when $b$ is $-1$, $0$ or $1$.

## Sources

- The mathlib Community, *mathlib4* at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842: [`Real.logb`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Log/Base.lean#L47 "Real.logb").
