# Sum over a finite Cartesian product

Let $A$ and $B$ be finite types, let $M$ be an additive commutative monoid and let $f:A\times B\to M$. Then

$$
\sum_{z\in A\times B}f(z)=\sum_{a\in A}\sum_{b\in B}f((a,b)).
$$

Neither type is required to be nonempty. An empty sum denotes the zero of $M$.

## Sources

- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, [Fintype.sum_prod_type](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Fintype/BigOperators.lean#L274-L278), the additive declaration generated from `Fintype.prod_prod_type`.
