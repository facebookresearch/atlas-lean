# Reindexing an unordered sum by a bijection

Let $M$ be a commutative additive monoid equipped with a topology. Let $e:J\to I$ be a bijection of sets, $f:I\to M$ a family and $a\in M$. Then the family $(f(e(j)))_{j\in J}$ has sum $a$ if and only if $(f(i))_{i\in I}$ has sum $a$.

Having sum $a$ means that the net of partial sums over finite subsets, directed by inclusion, converges to $a$. For an empty index set the net consists of the empty sum $0$.

## Sources

- Mathlib, [`Equiv.hasSum_iff`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Algebra/InfiniteSum/Basic.lean#L172-L174 "Equiv.hasSum_iff"), the additive form of `Equiv.hasProd_iff`.
