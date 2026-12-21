# Differentiability of pointwise scalar multiplication

Let $K$ be a nontrivially normed field and $E,F$ normed vector spaces over $K$. Let $A$ be a normed ring with a normed $K$-algebra structure. Suppose $F$ is also a left $A$-module, with $(t a)u=t(au)$ for $t\in K$, $a\in A$ and $u\in F$. Assume the action satisfies

$$
\|au-av\|\le\|a\|\,\|u-v\|,\qquad \|au-bu\|\le\|a-b\|\,\|u\|
$$

for all $a,b\in A$ and $u,v\in F$. If $c:E\to A$ and $g:E\to F$ are Fréchet differentiable over $K$ at $x\in E$, then so is $y\mapsto c(y)g(y)$ at $x$.

## Sources

- Mathlib, [`DifferentiableAt.smul`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Calculus/FDeriv/Mul.lean#L84 "DifferentiableAt.smul").
