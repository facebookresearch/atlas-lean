# Restricting a sum to a set containing the support

Let $I$ be a set and $A$ a commutative additive monoid with a topology. For a function
$f:I\to A$, suppose $S\subseteq I$ contains every $i$ with $f(i)\ne 0$. Then

$$\sum_{i\in S}f(i)=\sum_{i\in I}f(i).$$

The sums are unconditional: take the net of partial sums over finite subsets ordered by
inclusion. For finite support use the sum over the support, with empty sum $0$. Otherwise
use $0$ if the net has no limit or if $0$ is a limit, and in all other cases use a fixed
choice from the set of limits. Neither continuity of addition nor uniqueness of limits is
assumed.

## Sources

- The mathlib Community, *mathlib4*, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`,
  [`tsum_subtype_eq_of_support_subset`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Algebra/InfiniteSum/Basic.lean#L585-L588),
  the additive declaration generated from `tprod_subtype_eq_of_mulSupport_subset`;
  [unconditional summation and the choice of sum](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Algebra/InfiniteSum/Defs.lean#L89-L148).
