# Cauchy–Hadamard formula for a formal multilinear series

Let $\mathbb K$ be a nontrivially normed field and let $E$ and $F$ be normed spaces over $\mathbb K$. Let $p=(p_n)_{n\ge 0}$ be a formal multilinear series from $E$ to $F$: each $p_n$ is a continuous $n$-linear map $E^n\to F$, and $\|p_n\|$ is its operator norm. The radius of convergence of $p$ is

$$r(p)=\sup\{r\ge 0:\ \text{the sequence }(\|p_n\|\,r^n)_{n\ge 0}\text{ is bounded}\}\in[0,\infty].$$

Then

$$r(p)^{-1}=\limsup_{n\to\infty}\|p_n\|^{1/n},$$

where both sides lie in $[0,\infty]$, with $0^{-1}=\infty$ and $\infty^{-1}=0$.

## Sources

- Mathlib, `FormalMultilinearSeries.radius_inv_eq_limsup` in `Mathlib.Analysis.Analytic.RadiusLiminf`, at the pinned commit <https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Analytic/RadiusLiminf.lean#L66-L67>, with the radius `FormalMultilinearSeries.radius` of `Mathlib.Analysis.Analytic.ConvergenceRadius` <https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Analytic/ConvergenceRadius.lean#L109-L110>.
