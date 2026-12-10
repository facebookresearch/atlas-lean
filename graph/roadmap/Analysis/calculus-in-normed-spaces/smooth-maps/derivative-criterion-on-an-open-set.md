# The derivative criterion for one more order on an open set

Let $E,F$ be normed spaces over a nontrivially normed field $K$, let $s\subseteq E$ be open and let $f:E\to F$. For a finite order $n\ge0$, $f$ is $C^{n+1}$ on $s$ if and only if $f$ is differentiable on $s$ and its ambient Fréchet derivative $x\mapsto Df(x)$ is $C^n$ on $s$. In particular, continuity of that derivative is enough for the step from differentiability to $C^1$.

The general criterion allows $n=\infty$ or $n=\omega$ as well. It characterizes $C^{n+1}$ by the same two conditions **and**, if $n=\omega$, the additional condition that $f$ is analytic on $s$. At infinite smooth order the successor is still infinite smooth order; it does not assert analyticity. Differentiability is a separate hypothesis: regularity of a totalized derivative alone does not supply it.

## Sources

- [Mathlib, `contDiffOn_succ_iff_fderiv_of_isOpen`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Calculus/ContDiff/Defs.lean#L891 "contDiffOn_succ_iff_fderiv_of_isOpen").
