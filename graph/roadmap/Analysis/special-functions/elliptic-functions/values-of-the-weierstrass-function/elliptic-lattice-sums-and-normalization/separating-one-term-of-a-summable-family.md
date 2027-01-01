# Separating one term of a summable family

Let $G$ be a Hausdorff abelian topological group written additively. Let $I$ be a set with decidable equality, $b\in I$ and $f:I\to G$ a family whose sums over finite subsets of $I$ converge as the subsets increase by inclusion. Define $g:I\to G$ by $g(b)=0$ and $g(i)=f(i)$ for $i\ne b$. Then

$$
\sum_{i\in I}f(i)=f(b)+\sum_{i\in I}g(i).
$$

## Sources

- Mathlib, [`Summable.tsum_eq_add_tsum_ite`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Algebra/InfiniteSum/Group.lean#L183-L189 "Summable.tsum_eq_add_tsum_ite"), the additive form of `Multipliable.tprod_eq_mul_tprod_ite`.
