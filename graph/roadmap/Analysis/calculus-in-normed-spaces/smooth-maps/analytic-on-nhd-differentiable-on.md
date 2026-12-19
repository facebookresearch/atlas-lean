# A function analytic at each point of a set is differentiable on it

Let $\mathbb K$ be a nontrivially normed field, let $E$ and $F$ be normed spaces over $\mathbb K$, let $s\subseteq E$ and let $f\colon E\to F$. Suppose that $f$ is analytic at every point $x\in s$: there are a formal multilinear series $q=(q_n)_{n\ge 0}$ from $E$ to $F$, with radius of convergence $r(q)=\sup\{r\ge 0:(\|q_n\|\,r^n)_{n\ge 0}\text{ is bounded}\}$, and a real number $\rho$ with $0<\rho\le r(q)$, such that $\sum_{n\ge 0}q_n(y,\dots,y)$ converges unconditionally to $f(x+y)$ for every $y\in E$ with $\|y\|<\rho$. Then $f$ is differentiable within $s$ at every point of $s$.

## Sources

- Mathlib, `AnalyticOnNhd.differentiableOn` in `Mathlib.Analysis.Calculus.FDeriv.Analytic`, at the pinned commit <https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Calculus/FDeriv/Analytic.lean#L181-L182>, with `AnalyticOnNhd` of `Mathlib.Analysis.Analytic.Basic` <https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Analytic/Basic.lean#L119-L120>.
