# Factorial bound for Picard iterates of two curves

Let $E$ be a real normed vector space, $I=[u,v]$ a closed real interval, $t_0\in I$ and $x_0\in E$.
Let $a,r,L,K\ge 0$ satisfy

$$
L\max\{v-t_0,t_0-u\}\le a-r.
$$

Write $B=\{y\in E:\|y-x_0\|\le a\}$. Suppose $f:\mathbb R\times E\to E$ satisfies

- $f(t,\cdot)$ is $K$-Lipschitz on $B$ for each $t\in I$;
- $f(\cdot,y)$ is continuous on $I$ for each $y\in B$;
- $\|f(t,y)\|\le L$ on $I\times B$.

Let $X$ consist of the $L$-Lipschitz curves $\gamma:I\to E$ with $\|\gamma(t_0)-x_0\|\le r$.
For $x\in E$ with $\|x-x_0\|\le r$, the Picard map $T_x:X\to X$ is given by

$$
(T_x\gamma)(t)=x+\int_{t_0}^t f(s,\gamma(s))\,ds.
$$

The integral is the oriented Bochner integral, taken to be zero if $E$ is not complete.
For any $\alpha,\beta\in X$, integer $n\ge 0$ and $t\in I$,

$$
\|(T_x^n\alpha)(t)-(T_x^n\beta)(t)\|
\le \frac{(K|t-t_0|)^n}{n!}\sup_{s\in I}\|\alpha(s)-\beta(s)\|.
$$

Here $T_x^n$ denotes iteration, $T_x^0$ is the identity and $0^0=1$. The interval may be a singleton.

## Sources

- Mathlib, `ODE.FunSpace.dist_iterate_next_apply_le` in `Mathlib.Analysis.ODE.PicardLindelof` (lines 329–333), with `IsPicardLindelof`, `ODE.FunSpace` and `ODE.FunSpace.next` in the same module, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.
- Integral convention at the same revision: `intervalIntegral` in `Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic` and `MeasureTheory.integral_of_not_completeSpace` in `Mathlib.MeasureTheory.Integral.Bochner.Basic`.
