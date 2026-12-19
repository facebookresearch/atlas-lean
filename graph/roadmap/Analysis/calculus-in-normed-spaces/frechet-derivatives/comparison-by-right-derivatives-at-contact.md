# Comparison by right derivatives at points of contact

Let $a,b\in\mathbb R$ and let $u,v:\mathbb R\to\mathbb R$ be continuous on $[a,b]$ with $u(a)\le v(a)$. Suppose both functions have right derivatives at every $t\in[a,b)$ and that

$$
u(t)=v(t)\quad\Longrightarrow\quad D^+u(t)<D^+v(t)\qquad (a\le t<b).
$$

Here $D^+$ denotes the derivative from the right, not an upper limit of difference quotients. Then $u(t)\le v(t)$ for every $t\in[a,b]$. No derivative at $b$ is required. For $b=a$ the conclusion is the initial inequality, and for $b<a$ the conclusion is vacuous.

## Sources

- Mathlib, [`image_le_of_deriv_right_lt_deriv_boundary'`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Calculus/MeanValue.lean#L166-L172) (both derivatives taken from the right, with a non-strict conclusion).
