# Polynomial forms and realization are contravariantly adjoint

For every simplicial K and graded-commutative differential rational algebra A, there is a natural bijection Hom_cdga(A,A_PL(K))≅Hom_SSet(K,⟨A⟩). Equivalently A_PL:SSet→CDGA^op is left adjoint to realization. The target simplex/form cochain algebra is regarded as integer-graded by extension by zero in all negative degrees.

## Proof sketch

Given φ, send σ∈K_n to the cochain-algebra map a↦(φ(a))σ. Compatibility makes this a simplicial map. Conversely a simplicial map assigns compatible evaluations on every simplex, giving a degree-preserving unital algebra map A→A_PL(K) commuting with d. The constructions are inverse componentwise and natural by precomposition and reindexing.

## Depends on

- [The simplicial realization functor of a cochain algebra](sullivan-realization-functor.md)
- [The polynomial-form system on a simplicial set](../simplex-forms/polynomial-simplex-coefficient-system.md)
- [Sullivan’s polynomial differential forms](../../../sullivan-polynomial-forms.md)

## Sources

- Dennis Sullivan, Infinitesimal computations in topology, Publications Mathématiques de l’IHÉS 47 (1977), 269–331 — [source edition](https://www.numdam.org/item/PMIHES_1977__47__269_0.pdf), Sullivan §8 definition and universal differential system, pp300–301; explicit adjunction construction.
