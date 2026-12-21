# Right-derivative fencing on a closed interval

Let $a,b\in\mathbb R$ and $f,B:\mathbb R\to\mathbb R$ be continuous on $[a,b]$, with $f(a)\le B(a)$. Suppose that for every $x\in[a,b)$ the two functions have right derivatives $d_f(x)$ and $d_B(x)$, taken within $[x,\infty)$, and that

$$
f(x)=B(x)\quad\Longrightarrow\quad d_f(x)<d_B(x)
$$

for every such $x$. Then $f(x)\le B(x)$ for all $x\in[a,b]$. The conclusion is vacuous for $b<a$ and is just the initial inequality for $b=a$.

Source: Mathlib, [`image_le_of_deriv_right_lt_deriv_boundary'`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Calculus/MeanValue.lean#L166 "image_le_of_deriv_right_lt_deriv_boundary'").
