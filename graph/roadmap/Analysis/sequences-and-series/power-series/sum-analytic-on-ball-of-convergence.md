# The sum of a power series is analytic on its ball of convergence

Let $\mathbb K$ be a nontrivially normed field, let $E$ be a normed space and $F$ a Banach space over $\mathbb K$, and let $p=(p_n)_{n\ge 0}$ be a formal multilinear series from $E$ to $F$: each $p_n$ is a continuous $n$-linear map $E^n\to F$, with operator norm $\|p_n\|$. Let

$$r(p)=\sup\{r\ge 0:\ \text{the sequence }(\|p_n\|\,r^n)_{n\ge 0}\text{ is bounded}\}\in[0,\infty]$$

be its radius of convergence, and let $S\colon E\to F$ send $x$ to the unconditional sum of $\sum_{n\ge 0}p_n(x,\dots,x)$, and to $0$ when that series has no unconditional sum. Then $S$ is analytic at every point $x_0\in E$ with $\|x_0\|<r(p)$: there are a formal multilinear series $q$ from $E$ to $F$ and a real number $\rho$ with $0<\rho\le r(q)$ such that $\sum_{n\ge 0}q_n(y,\dots,y)$ converges unconditionally to $S(x_0+y)$ for every $y\in E$ with $\|y\|<\rho$.

## Sources

- Mathlib, `FormalMultilinearSeries.analyticOnNhd` in `Mathlib.Analysis.Analytic.ChangeOrigin`, at the pinned commit <https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Analytic/ChangeOrigin.lean#L405-L407>, with the sum `FormalMultilinearSeries.sum` <https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Analytic/ConvergenceRadius.lean#L62-L63> and the notions `HasFPowerSeriesOnBall` <https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Analytic/Basic.lean#L73-L79>, `AnalyticAt` <https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Analytic/Basic.lean#L109-L110> and `AnalyticOnNhd` <https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Analytic/Basic.lean#L119-L120> of `Mathlib.Analysis.Analytic.Basic`.
