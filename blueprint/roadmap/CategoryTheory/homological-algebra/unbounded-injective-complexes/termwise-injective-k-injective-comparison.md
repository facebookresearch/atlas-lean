# Termwise-injective comparison for a K-injective complex

Let C be a Grothendieck abelian category and choose a functorial fibrant replacement eta_I:I→J(I) in its injective model of unbounded cochain complexes. If I is K-injective, eta_I is a chain homotopy equivalence, and J(I) is both termwise injective and K-injective.

## Proof sketch

The injective model’s fibrant-object characterization makes J(I) termwise injective and K-injective, and its replacement map is a quasi-isomorphism. Apply the K-injective quasi-isomorphism theorem to eta_I. For an existing augmentation A→I, composing with eta_I supplies the stronger representative while preserving the derived object.

## Depends on

- [Functorial unbounded injective replacement](functorial-injective-fibrant-replacement.md)

## Proof depends on

- [Quasi-isomorphisms of K-injective complexes](k-injective-quasi-isomorphism-homotopy-equivalence.md)
- [Fibrant complexes in the injective model](injective-model-fibrant-complex.md)

## Sources

- Beke, “Sheafifiable homotopy model categories,” Mathematical Proceedings of the Cambridge Philosophical Society 129 (2000), 447–473 — [source edition](https://doi.org/10.1017/S0305004100004722), Theorem1.7, Proposition3.13 and Remark3.15: the unbounded fibrant replacement functor.
- Mathlib, cochain K-injective morphisms, pinned fc4f59e577feb1a4956671bc04ac18aaaf8cd842 — [source edition](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Homology/DerivedCategory/KInjective.lean), CochainComplex.IsKInjective.quasiIso_iff, full type and proof.
