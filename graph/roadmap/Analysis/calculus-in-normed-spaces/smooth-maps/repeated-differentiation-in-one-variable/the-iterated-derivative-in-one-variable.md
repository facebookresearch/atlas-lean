# The iterated derivative in one variable

Let $K$ be a nontrivially normed field, $E$ a normed $K$-space, and $f:K→E$. For a natural number $n$, the $n$th iterated derivative at $x∈K$ is the $n$th Fréchet derivative of $f$ at $x$, evaluated on $n$ copies of the scalar $1$. At order zero this gives $f(x)$. Mathlib uses the total Fréchet derivative, with value zero when no derivative exists; the definition does not assume that $f$ is smooth.

Source: Mathlib, [`iteratedDeriv`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Calculus/IteratedDeriv/Defs.lean#L55 "iteratedDeriv").
