# Iterated derivatives under dilation

Let $K$ be a nontrivially normed field, $j$ a nonnegative integer and $f:K\to K$ a function of class $C^j$ over $K$. For every $c\in K$, put $g(x)=f(cx)$. Then for every $x\in K$,

$$
g^{(j)}(x)=c^j f^{(j)}(cx).
$$

Here the zeroth derivative is the function itself and $c^0=1$ even for $c=0$.

## Sources

- [Mathlib, `iteratedDeriv_comp_const_mul`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Calculus/IteratedDeriv/Lemmas.lean#L399 "iteratedDeriv_comp_const_mul").
