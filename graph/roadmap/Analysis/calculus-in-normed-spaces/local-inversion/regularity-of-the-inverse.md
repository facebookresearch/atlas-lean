# Higher regularity of the inverse on the target

Let $E,F$ be normed spaces over a nontrivially normed field $K$, with $E$ complete. Suppose $f:E\to F$ and $g:F\to E$ restrict to mutually inverse continuous maps between open sets $S\subseteq E$ and $T\subseteq F$. Fix $y\in T$ and let $n$ be a nonnegative integer, $\infty$ (smooth) or $\omega$ (analytic).

If $f$ is $C^n$ at $g(y)$ and has a Fréchet derivative there that is a continuous $K$-linear bijection with continuous inverse, then $g$ is $C^n$ at $y$. The derivative hypothesis applies even when $n=0$.

## Sources

- Mathlib, `OpenPartialHomeomorph.contDiffAt_symm` (`Mathlib.Analysis.Calculus.ContDiff.Operations`, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, lines 888–891).
