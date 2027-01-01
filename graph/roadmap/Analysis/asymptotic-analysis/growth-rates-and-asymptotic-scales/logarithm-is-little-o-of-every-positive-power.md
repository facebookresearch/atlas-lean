# The logarithm grows more slowly than every positive power

For each real $r>0$, the natural logarithm satisfies $\log x=o(x^r)$ as the
real variable $x$ tends to $+\infty$. That is, for every real $\varepsilon>0$
there is a real $X>0$ such that $|\log x|\le \varepsilon x^r$ for all $x\ge X$.

## Sources

- Mathlib, [`isLittleO_log_rpow_atTop`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Pow/Asymptotics.lean#L355 "isLittleO_log_rpow_atTop").
