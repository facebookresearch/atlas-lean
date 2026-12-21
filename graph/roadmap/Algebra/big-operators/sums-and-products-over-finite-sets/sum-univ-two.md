# Sum over the indices zero and one

Let $M$ be an additive commutative monoid and $f$ a function from $\{0,1\}$ (the type `Fin 2`) to $M$. Then

$$
\sum_{i\in\{0,1\}} f(i) = f(0)+f(1).
$$

## Sources

- Mathlib, [`Fin.sum_univ_two`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/BigOperators/Fin.lean#L110-L112), the additive form of `Fin.prod_univ_two`.
