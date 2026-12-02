# Composition of continuously differentiable maps on sets

Let $E,F,G$ be normed spaces over a nontrivially normed field $K$. Suppose $f:E\to F$ is $C^n$ on $s\subseteq E$, $g:F\to G$ is $C^n$ on $t\subseteq F$, and $f(s)\subseteq t$. Then $g\circ f$ is $C^n$ on $s$, for the same order $n$ (finite, smooth or analytic). The sets need not be open: regularity is taken within the indicated sets, and the image condition puts each value of the inner map where the outer regularity is known.

## Sources

- [Mathlib, `ContDiffOn.comp`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Calculus/ContDiff/Comp.lean#L125 "ContDiffOn.comp").
