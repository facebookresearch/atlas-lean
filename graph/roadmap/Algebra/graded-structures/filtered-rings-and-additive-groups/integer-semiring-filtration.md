# Constructing an integer-indexed semiring filtration

Let $R$ be a unital semiring and let $S$ be a preordered collection of subsets of $R$. Suppose $F:\mathbb Z\to S$ is monotone, $1_R\in F(0)$, and $x\in F(i)$ and $y\in F(j)$ imply $xy\in F(i+j)$ for every $i,j\in\mathbb Z$. Then $F$, with earlier part $L(n)=F(n-1)$, is a ring filtration. Here $F(n-1)$ plays the role of the least upper bound of all strictly earlier levels, not of an additional independently chosen family.

## Sources

- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [IsRingFiltration.mk_int](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/FilteredAlgebra/Basic.lean#L78 "IsRingFiltration.mk_int").
