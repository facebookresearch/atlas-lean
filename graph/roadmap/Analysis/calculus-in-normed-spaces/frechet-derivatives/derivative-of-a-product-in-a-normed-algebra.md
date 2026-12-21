# Derivative of a product of functions with values in a normed algebra

Let $\mathbb K$ be a nontrivially normed field, let $\mathcal A$ be a normed ring that is a normed algebra over $\mathbb K$, and let $c, d : \mathbb K \to \mathcal A$ and $x \in \mathbb K$. If $c$ has derivative $c'$ at $x$ and $d$ has derivative $d'$ at $x$, then the pointwise product $t \mapsto c(t)\, d(t)$ has derivative

$$c'\, d(x) + c(x)\, d'$$

at $x$. The factors keep their order, as $\mathcal A$ need not be commutative; no completeness is assumed.

## Sources

- Mathlib, [`HasDerivAt.mul`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Calculus/Deriv/Mul.lean#L254 "HasDerivAt.mul").
