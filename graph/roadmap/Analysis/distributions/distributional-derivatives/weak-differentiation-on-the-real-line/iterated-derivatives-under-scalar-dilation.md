# Iterated derivatives under scalar dilation

Let $K$ be a nontrivially normed field, $n$ a nonnegative integer and $f:K\to K$ a function of class $C^n$ over $K$. For any $c\in K$, define $g(x)=f(cx)$. Then for every $x\in K$,

$$
g^{(n)}(x)=c^n f^{(n)}(cx).
$$

The derivative of order zero is the function itself, and $c^0=1$ also when $c=0$.

## Sources

- Mathlib, [`iteratedDeriv_comp_const_mul`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Calculus/IteratedDeriv/Lemmas.lean#L399-L401), with the field assumption at [lines 21–24](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Calculus/IteratedDeriv/Lemmas.lean#L21-L24).
