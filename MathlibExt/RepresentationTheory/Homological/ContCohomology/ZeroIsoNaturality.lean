/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RepresentationTheory.Homological.ContCohomology.Functoriality
public import Mathlib.RepresentationTheory.Homological.ContCohomology.LowDegree

/-! # Naturality of the identification of `H⁰` with the invariants

Mathlib's `ContinuousCohomology.zeroIso A` identifies the zeroth continuous cohomology
`H⁰(G, A)` of a topological representation `A` of a topological group `G` with the invariants of
`A`. It is natural in `A`: for a morphism `f : A ⟶ B`, the map `H⁰(G, A) ⟶ H⁰(G, B)` induced by
`f` corresponds to the map of invariants induced by `f`
(`ContinuousCohomology.map_id_comp_zeroIso_hom`), as Mathlib's
`groupCohomology.map_id_comp_H0Iso_hom` states for discrete group cohomology.
-/

@[expose] public section

open CategoryTheory TopRep

namespace ContinuousCohomology

variable {k G : Type*} [Ring k] [TopologicalSpace k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G]

/-- Let `f : A ⟶ B` be a morphism of topological representations of a topological group `G` over
`k`. Then the map `H⁰(G, A) ⟶ H⁰(G, B)` induced by `f`, followed by the identification
`zeroIso B` of `H⁰(G, B)` with the invariants of `B`, equals the identification `zeroIso A`
followed by the map of invariants induced by `f`. -/
@[reassoc]
theorem map_id_comp_zeroIso_hom {A B : TopRep k G} (f : A ⟶ B) :
    map (.id G) f 0 ≫ (zeroIso B).hom = (zeroIso A).hom ≫ (invariantsFunctor k G).map f := by
  have h (X : TopRep k G) : π X 0 ≫ (zeroIso X).hom =
      (cocycles₀Iso X).hom ≫ (TopModuleCat.ofIso (d₀kerIso X)).hom := by
    simp [zeroIso, π]
  refine (cancel_epi (π A 0)).1 ((π_map_assoc (ContinuousMonoidHom.id G) f 0 _).trans ?_)
  rw [h, reassoc_of% (h A)]
  ext z
  change ((homogeneousCochains B).iCycles 0 (cocyclesMap (.id G) f 0 z)).1 1 =
    f.hom (((homogeneousCochains A).iCycles 0 z).1 1)
  exact congrArg (fun c => c.1 1) (ConcreteCategory.congr_hom
    (HomologicalComplex.cyclesMap_i (cochainsMap (.id G) f) 0) z)

end ContinuousCohomology
