# The function $x \mapsto x \log x$ is strictly decreasing on the interval from $0$ to $1/e$

Let $\log$ be the natural logarithm, with the convention $\log 0 = 0$. The function $x \mapsto x \log x$ is strictly decreasing on the closed interval $[0, e^{-1}]$: for all real numbers $x$ and $y$ with $0 \le x < y \le e^{-1}$,

$$y \log y < x \log x.$$

## Sources

- The mathlib Community, *mathlib4* at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842: `Real.mul_log_strictAntiOn`, https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Log/Monotone.lean#L39-L40.
