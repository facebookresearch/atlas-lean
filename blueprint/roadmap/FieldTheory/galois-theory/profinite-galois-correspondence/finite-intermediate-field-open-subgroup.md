# Finite intermediate fields give exactly open fixing groups

For a Galois extension E/k and an intermediate field L, Gal(E/L) is open in the Krull topology if and only if L/k is finite-dimensional.

## Proof sketch

A finite intermediate field has an open fixing group by the Krull neighborhood definition. Conversely, an open fixing group contains one fixing a finite intermediate field; pass to its finite normal closure and use the reversed Galois correspondence to contain L in that finite field.

## Sources

- Mathlib, pinned fc4f59e577feb1a4956671bc04ac18aaaf8cd842 — [source edition](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/FieldTheory/Galois/Infinite.lean), InfiniteGalois.isOpen_iff_finite237–255.
