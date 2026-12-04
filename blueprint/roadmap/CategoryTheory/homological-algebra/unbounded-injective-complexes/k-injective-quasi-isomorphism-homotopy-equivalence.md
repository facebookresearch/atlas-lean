# Quasi-isomorphisms of K-injective complexes

Let C be an abelian category and let I,J be cochain complexes indexed by Z which are K-injective: every map from an acyclic complex is chain-homotopic to zero. A chain map f:I→J is a quasi-isomorphism if and only if f is a chain homotopy equivalence.

## Proof sketch

The functor from the homotopy category to the derived category is fully faithful on maps into a K-injective target. A quasi-isomorphism has an inverse in the derived category; lift it through this bijection and use injectivity to verify the two inverse identities in the homotopy category. The converse follows because a chain homotopy equivalence induces isomorphisms on homology.

## Sources

- Mathlib, cochain K-injective morphisms, pinned fc4f59e577feb1a4956671bc04ac18aaaf8cd842 — [source edition](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Homology/DerivedCategory/KInjective.lean), CochainComplex.IsKInjective.quasiIso_iff, lines 48–59; Qh_map_bijective, lines 39–46; the standard derived-category instance is local to the proof, not an extra outer hypothesis.
