# A binomial bound for a bilinear combination

Over a nontrivially normed field let $B:E×F→G$ be continuous bilinear between normed spaces. Suppose $f:D→E$ and $g:D→F$ on a normed space $D$ are of class $C^N$. For every natural $n≤N$ and point $x$, the norm of the $n$th derivative of $y↦B(f(y),g(y))$ at $x$ is at most $‖B‖∑_{i=0}^n\binom ni‖D^if(x)‖‖D^{n-i}g(x)‖$. Here $D^i$ denotes the iterated Fréchet derivative.

Source: Mathlib, [`ContinuousLinearMap.norm_iteratedFDeriv_le_of_bilinear`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Calculus/ContDiff/Bounds.lean#L201 "ContinuousLinearMap.norm_iteratedFDeriv_le_of_bilinear").
