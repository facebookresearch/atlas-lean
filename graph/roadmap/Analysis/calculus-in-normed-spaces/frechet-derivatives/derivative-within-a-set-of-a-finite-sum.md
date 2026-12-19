# Derivative within a set of a finite sum

Let $K$ be a nontrivially normed field, $F$ a normed vector space over $K$, $s\subseteq K$ and $x\in K$. For a finite set $u$ of indices, suppose each $A_i:K\to F$ with $i\in u$ has derivative $v_i$ at $x$ within $s$. Then $y\mapsto\sum_{i\in u} A_i(y)$ has derivative $\sum_{i\in u} v_i$ at $x$ within $s$.

## Sources

- Mathlib, [`HasDerivWithinAt.fun_sum`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Calculus/Deriv/Add.lean#L210).
