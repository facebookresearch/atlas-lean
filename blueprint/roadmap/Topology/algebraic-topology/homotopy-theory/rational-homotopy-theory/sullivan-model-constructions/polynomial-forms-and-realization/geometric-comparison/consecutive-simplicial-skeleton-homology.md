# Relative homology of consecutive simplicial skeleta

For every K and n≥0, with K^(−1)=∅, Hq C_*(K^n,K^(n−1);Q) is zero for q≠n and is the free rational vector space on nondegenerate n-simplices for q=n. Each basis class is represented by its oriented characteristic simplex.

## Proof sketch

Naturality of normalization compares the raw pair cokernel with the normalized pair cokernel. The absolute normalizations are chain homotopy equivalences, so the relative long exact sequence gives a relative quasi-isomorphism. The normalized cokernel has only its degree-n nondegenerate basis: every face lies in the preceding skeleton. Its differential is therefore zero. The case n=0 uses the empty subcomplex and all vertices.

## Depends on

- [The relative simplicial-chain bifunctor](../../../../../../simplicial-homotopy-theory/simplicial-chain-models/relative-simplicial-chain-complex.md)

## Proof depends on

- [The chain homotopy equivalence to normalized simplicial chains](../../../../../../simplicial-homotopy-theory/simplicial-chain-models/simplicial-chain-normalization-equivalence.md)
- [Normalized simplicial chains with arbitrary coefficients](../../../../../../simplicial-homotopy-theory/simplicial-chain-models/normalized-simplicial-chain-complex.md)

## Sources

- The mathlib Community, mathlib4, exact pinned revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842 — [source edition](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/AlgebraicTopology/SimplicialSet/Homology/Nondegenerate.lean), normalized generators, their differential, zero degenerate generators and normalization naturality.
- The mathlib Community, mathlib4, exact pinned revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842 — [source edition](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/AlgebraicTopology/SimplicialSet/Homology/Relative.lean), relative short complex and natural homology exact sequences.
