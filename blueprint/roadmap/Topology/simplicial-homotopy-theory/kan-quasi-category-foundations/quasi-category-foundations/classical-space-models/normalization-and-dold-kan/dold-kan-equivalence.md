# The Dold–Kan equivalence

For any abelian category A, normalized Moore complexes give an equivalence SimplicialObject(A)≃ChainComplex(A,N), with differentials lowering degree. Denote its inverse by Γ. Over Q it gives a natural identification NΓL≅L for every nonnegative chain complex L.

## Proof sketch

The native construction projects the alternating-face complex onto its normalized summand, constructs Γ from sums indexed by simplex surjections, and proves both comparison maps are isomorphisms using the degeneracy decomposition. Apply the pinned equivalence.

## Informally uses

- [Normalized Moore complexes](normalized-moore-complex.md)

## Sources

- Mathlib, CategoryTheory.Abelian.DoldKan.equivalence at pinned revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842 — [source edition](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/AlgebraicTopology/DoldKan/Equivalence.lean), N and Γ, lines 149–155; equivalence, lines 175–183; proof overview, lines 10–113.
