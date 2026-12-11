# The preceding integer level supplies the earlier part

Let $S$ be any preordered set and let $F:\mathbb Z\to S$ be monotone, using the usual order on $\mathbb Z$. Then $F$, with earlier levels chosen to be $L(n)=F(n-1)$, is a filtration: for every integer $n$, $F(n-1)$ is a least upper bound in $S$ of the $F(i)$ with $i<n$. It is not necessary to assume that an arbitrary family in $S$ has a supremum.

## Sources

- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [IsFiltration.mk_int](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/FilteredAlgebra/Basic.lean#L58 "IsFiltration.mk_int").
