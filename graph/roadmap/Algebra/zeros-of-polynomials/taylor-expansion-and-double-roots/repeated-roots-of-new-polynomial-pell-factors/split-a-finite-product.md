# Splitting a product by a predicate

Let $S$ be a finite subset of a type $I$, let $p$ be a predicate on $I$ with both $p$ and its negation decidable, and let $f:I\to M$ take values in a commutative monoid $M$. Then

$$
\left(\prod_{x\in S,\ p(x)}f(x)\right)
\left(\prod_{x\in S,\ \neg p(x)}f(x)\right)=\prod_{x\in S}f(x).
$$

An empty product is the identity of $M$.

## Sources

- Mathlib, [`Finset.prod_filter_mul_prod_filter_not`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/BigOperators/Group/Finset/Basic.lean#L144-L146 "Finset.prod_filter_mul_prod_filter_not").
