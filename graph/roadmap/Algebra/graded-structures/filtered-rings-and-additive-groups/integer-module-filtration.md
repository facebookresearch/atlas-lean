# Constructing an integer-indexed module filtration

Let $R$ be a unital semiring and $M$ a left $R$-module with an additive commutative monoid as its underlying additive structure. Let $F(n)$ and $G(n)$ range in preordered collections of subsets of $R$ and $M$, respectively, for $n\in\mathbb Z$. Assume both families are monotone, $1_R\in F(0)$, and for all integers $i,j$:

- $r\in F(i)$ and $s\in F(j)$ imply $rs\in F(i+j)$;
- $r\in F(i)$ and $m\in G(j)$ imply $r\,m\in G(i+j)$.

Equip $F$ with the integer ring filtration whose earlier level at $n$ is $F(n-1)$. Then $G$ is a module filtration over it with earlier module level $G(n-1)$. Both index combinations here are ordinary integer addition.

## Sources

- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [IsModuleFiltration.mk_int](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/FilteredAlgebra/Basic.lean#L100 "IsModuleFiltration.mk_int").
