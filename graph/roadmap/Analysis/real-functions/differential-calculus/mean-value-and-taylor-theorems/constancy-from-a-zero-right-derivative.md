# Constancy from a zero right derivative

Let $E$ be a real normed vector space, $a,b\in\mathbb R$ and $f:\mathbb R\to E$. Suppose $f$ is continuous on $[a,b]$ and, at every $x\in[a,b)$, its derivative within $[x,\infty)$ is zero. Then

$$
f(x)=f(a)\qquad\text{for every }x\in[a,b].
$$

No derivative is required at $b$. For $a=b$ the conclusion is equality at the single point $a$; for $a>b$ it is vacuous.

Source: Mathlib, [`constant_of_has_deriv_right_zero`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Calculus/MeanValue.lean#L360-L364 "constant_of_has_deriv_right_zero").
