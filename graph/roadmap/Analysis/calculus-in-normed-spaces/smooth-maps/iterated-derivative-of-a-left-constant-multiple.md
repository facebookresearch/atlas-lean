# Iterated derivatives of a left constant multiple

Let $K$ be a nontrivially normed field and $A$ a normed division ring with a normed $K$-algebra structure. For every function $f:K\to A$, $c\in A$, $x\in K$ and nonnegative integer $n$,

$$
D^n(y\mapsto c f(y))(x)=c\,D^n f(x).
$$

Here $D^0 f=f$ and $D^{j+1}f$ is the derivative over $K$ of $D^j f$, with value zero wherever that derivative does not exist. No differentiability assumption is required.

## Sources

- [Mathlib, `iteratedDeriv_const_mul_field`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Calculus/IteratedDeriv/Lemmas.lean#L374 "iteratedDeriv_const_mul_field").
