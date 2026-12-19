# Order of vanishing as a local factorisation

Let $\mathbb K$ be a nontrivially normed field, let $E$ be a normed vector space over $\mathbb K$, and let $f\colon\mathbb K\to E$ be analytic at a point $z_0\in\mathbb K$. The order of vanishing $\operatorname{ord}_{z_0}f\in\{0,1,2,\dots\}\cup\{\infty\}$ is $\infty$ if $f$ vanishes at every point of some neighbourhood of $z_0$. Otherwise there is an integer $m\ge 0$ with $f(z)=(z-z_0)^m\,g(z)$ for all $z$ near $z_0$, for some $g\colon\mathbb K\to E$ analytic at $z_0$ with $g(z_0)\ne 0$, and $\operatorname{ord}_{z_0}f$ is such an $m$, chosen once and for all. Here $(z-z_0)^m\,g(z)$ is the scalar multiple of the vector $g(z)$.

For every integer $n\ge 0$, $\operatorname{ord}_{z_0}f=n$ if and only if there is a function $g\colon\mathbb K\to E$, analytic at $z_0$ with $g(z_0)\ne 0$, such that $f(z)=(z-z_0)^n\,g(z)$ for all $z$ in some neighbourhood of $z_0$.

## Sources

- Mathlib, `AnalyticAt.analyticOrderAt_eq_natCast` in `Mathlib.Analysis.Analytic.Order`, with the order
  `analyticOrderAt` defined in the same file, at the pinned commit
  <https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Analytic/Order.lean#L90-L94>.
