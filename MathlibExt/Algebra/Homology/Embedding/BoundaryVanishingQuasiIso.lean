/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.Embedding.BoundaryVanishingComparison
public import MathlibExt.Algebra.Homology.Embedding.BoundaryVanishingHomology
public import MathlibExt.Algebra.Homology.Embedding.BoundaryVanishingNaturality
public import Mathlib.Algebra.Homology.Embedding.ExtendHomology
public import Mathlib.Algebra.Homology.QuasiIso

/-!
# Quasi-isomorphisms from vanishing boundary differentials

Outgoing boundary vanishing gives the inclusion of the extended restriction
into K, and incoming boundary vanishing gives the reverse projection.
Their composite on the extended restriction is the identity. At an image
degree, the opposite composite has identity middle component, so the induced
homology maps are inverse.

Both comparisons are quasi-isomorphisms exactly when the homology of K
vanishes outside the embedding image. Outside objects may be nonzero.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

universe u v w w'

namespace HomologicalComplex

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C] [HasZeroObject C]
  {I : Type w} {J : Type w'} {c : ComplexShape I} {d : ComplexShape J}
  (K : HomologicalComplex C d) (e : c.Embedding d) [e.IsRelIff]
  (hout : ∀ i, e.BoundaryLE i → K.d (e.f i) (d.next (e.f i)) = 0)
  (hin : ∀ i, e.BoundaryGE i → K.d (d.prev (e.f i)) (e.f i) = 0)

include hout hin

section Image

variable (j : I) [K.HasHomology (e.f j)] [(K.stupidTrunc e).HasHomology (e.f j)]

/-- The ambient comparison composite induces the identity on homology
at an image degree because its middle component is the identity. -/
theorem homologyMap_π_ιStupidTruncOfBoundaryVanishing_image :
    homologyMap (πStupidTruncOfBoundaryVanishing K e hin) (e.f j) ≫
        homologyMap (ιStupidTruncOfBoundaryVanishing K e hout) (e.f j) = 𝟙 _ := by
  have hτ :
      ((shortComplexFunctor C d (e.f j)).map
        (πStupidTruncOfBoundaryVanishing K e hin ≫
          ιStupidTruncOfBoundaryVanishing K e hout)).τ₂ =
        ((shortComplexFunctor C d (e.f j)).map (𝟙 K)).τ₂ := by
    change (πStupidTruncOfBoundaryVanishing K e hin).f (e.f j) ≫
        (ιStupidTruncOfBoundaryVanishing K e hout).f (e.f j) = 𝟙 (K.X (e.f j))
    rw [πStupidTruncOfBoundaryVanishing_f_image,
      ιStupidTruncOfBoundaryVanishing_f_image]
    exact (K.stupidTruncXIso e (i := j) rfl).inv_hom_id
  have hh := ShortComplex.homologyMap_eq_of_τ₂_eq hτ
  change homologyMap (πStupidTruncOfBoundaryVanishing K e hin ≫
      ιStupidTruncOfBoundaryVanishing K e hout) (e.f j) =
    homologyMap (𝟙 K) (e.f j) at hh
  simpa only [homologyMap_comp, homologyMap_id] using hh

/-- The actual inclusion and projection give inverse homology maps
at an image degree under the two boundary-vanishing conditions. -/
def boundaryVanishingComparisonHomologyIso :
    (K.stupidTrunc e).homology (e.f j) ≅ K.homology (e.f j) where
  hom := homologyMap (ιStupidTruncOfBoundaryVanishing K e hout) (e.f j)
  inv := homologyMap (πStupidTruncOfBoundaryVanishing K e hin) (e.f j)
  hom_inv_id := by
    rw [← homologyMap_comp, ιStupidTruncOfBoundaryVanishing_π K e hout hin,
      homologyMap_id]
  inv_hom_id := homologyMap_π_ιStupidTruncOfBoundaryVanishing_image K e hout hin j

@[simp]
theorem boundaryVanishingComparisonHomologyIso_hom :
    (boundaryVanishingComparisonHomologyIso K e hout hin j).hom =
      homologyMap (ιStupidTruncOfBoundaryVanishing K e hout) (e.f j) := rfl

@[simp]
theorem boundaryVanishingComparisonHomologyIso_inv :
    (boundaryVanishingComparisonHomologyIso K e hout hin j).inv =
      homologyMap (πStupidTruncOfBoundaryVanishing K e hin) (e.f j) := rfl

theorem quasiIsoAt_ιStupidTruncOfBoundaryVanishing_image :
    QuasiIsoAt (ιStupidTruncOfBoundaryVanishing K e hout) (e.f j) :=
  (quasiIsoAt_iff_isIso_homologyMap _ _).2
    (inferInstanceAs (IsIso (boundaryVanishingComparisonHomologyIso K e hout hin j).hom))

theorem quasiIsoAt_πStupidTruncOfBoundaryVanishing_image :
    QuasiIsoAt (πStupidTruncOfBoundaryVanishing K e hin) (e.f j) :=
  (quasiIsoAt_iff_isIso_homologyMap _ _).2
    (inferInstanceAs (IsIso (boundaryVanishingComparisonHomologyIso K e hout hin j).inv))

end Image

section Global

variable [∀ j, K.HasHomology j] [∀ j, (K.stupidTrunc e).HasHomology j]

/-- The inclusion is a quasi-isomorphism exactly when K has zero homology
outside the embedding image. -/
theorem quasiIso_ιStupidTruncOfBoundaryVanishing_iff :
    QuasiIso (ιStupidTruncOfBoundaryVanishing K e hout) ↔
      ∀ j, (∀ i, e.f i ≠ j) → IsZero (K.homology j) := by
  rw [quasiIso_iff]
  constructor
  · intro h j hj
    have hE : (K.stupidTrunc e).ExactAt j :=
      (K.restriction e).extend_exactAt e j hj
    exact ((quasiIsoAt_iff_exactAt _ j hE).1 (h j)).isZero_homology
  · intro h j
    classical
    by_cases hj : ∃ i, e.f i = j
    · obtain ⟨i, rfl⟩ := hj
      exact quasiIsoAt_ιStupidTruncOfBoundaryVanishing_image K e hout hin i
    · have hj' : ∀ i, e.f i ≠ j := by simpa only [not_exists] using hj
      have hE : (K.stupidTrunc e).ExactAt j :=
        (K.restriction e).extend_exactAt e j hj'
      have hK : K.ExactAt j := by
        rw [exactAt_iff_isZero_homology]
        exact h j hj'
      exact (quasiIsoAt_iff_exactAt _ j hE).2 hK

/-- The projection has the same outside-homology criterion for being
a quasi-isomorphism. -/
theorem quasiIso_πStupidTruncOfBoundaryVanishing_iff :
    QuasiIso (πStupidTruncOfBoundaryVanishing K e hin) ↔
      ∀ j, (∀ i, e.f i ≠ j) → IsZero (K.homology j) := by
  rw [quasiIso_iff]
  constructor
  · intro h j hj
    have hE : (K.stupidTrunc e).ExactAt j :=
      (K.restriction e).extend_exactAt e j hj
    exact ((quasiIsoAt_iff_exactAt' _ j hE).1 (h j)).isZero_homology
  · intro h j
    classical
    by_cases hj : ∃ i, e.f i = j
    · obtain ⟨i, rfl⟩ := hj
      exact quasiIsoAt_πStupidTruncOfBoundaryVanishing_image K e hout hin i
    · have hj' : ∀ i, e.f i ≠ j := by simpa only [not_exists] using hj
      have hE : (K.stupidTrunc e).ExactAt j :=
        (K.restriction e).extend_exactAt e j hj'
      have hK : K.ExactAt j := by
        rw [exactAt_iff_isZero_homology]
        exact h j hj'
      exact (quasiIsoAt_iff_exactAt' _ j hE).2 hK

theorem quasiIso_ι_iff_πStupidTruncOfBoundaryVanishing :
    QuasiIso (ιStupidTruncOfBoundaryVanishing K e hout) ↔
      QuasiIso (πStupidTruncOfBoundaryVanishing K e hin) := by
  rw [quasiIso_ιStupidTruncOfBoundaryVanishing_iff K e hout hin,
    quasiIso_πStupidTruncOfBoundaryVanishing_iff K e hout hin]

end Global

end HomologicalComplex

namespace HomologicalComplex

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C] [HasZeroObject C]
  {I : Type w} {J : Type w'} {c : ComplexShape I} {d : ComplexShape J}
  (e : c.Embedding d) [e.IsRelIff] {K L : HomologicalComplex C d} (f : K ⟶ L)
  (houtK : ∀ i, e.BoundaryLE i → K.d (e.f i) (d.next (e.f i)) = 0)
  (hinK : ∀ i, e.BoundaryGE i → K.d (d.prev (e.f i)) (e.f i) = 0)
  (houtL : ∀ i, e.BoundaryLE i → L.d (e.f i) (d.next (e.f i)) = 0)
  (hinL : ∀ i, e.BoundaryGE i → L.d (d.prev (e.f i)) (e.f i) = 0)
  (j : I) [K.HasHomology (e.f j)] [L.HasHomology (e.f j)]
  [(K.stupidTrunc e).HasHomology (e.f j)] [(L.stupidTrunc e).HasHomology (e.f j)]

/-- The image-degree homology isomorphism is natural in maps of complexes
satisfying the two boundary-vanishing conditions. -/
@[reassoc]
theorem boundaryVanishingComparisonHomologyIso_naturality :
    homologyMap (stupidTruncMap f e) (e.f j) ≫
        (boundaryVanishingComparisonHomologyIso L e houtL hinL j).hom =
      (boundaryVanishingComparisonHomologyIso K e houtK hinK j).hom ≫
        homologyMap f (e.f j) := by
  have h := congrArg (fun g => homologyMap g (e.f j))
    (stupidTruncMap_ιStupidTruncOfBoundaryVanishing_naturality e f houtK houtL)
  simpa only [homologyMap_comp, boundaryVanishingComparisonHomologyIso_hom] using h

end HomologicalComplex
