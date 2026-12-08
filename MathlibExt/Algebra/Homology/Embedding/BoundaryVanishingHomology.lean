/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.Embedding.BoundaryVanishingShortComplex

/-!
# Local homology comparison from crossing-differential vanishing

The native short-complex maps at an image degree induce homology maps
under outgoing and incoming vanishing respectively. Two-sided vanishing
makes their middle maps inverse, so the homology maps are inverse even
when the endpoint objects outside the image are nonzero. All homology
objects and kernel/cokernel maps are the existing native ones.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v w w'

namespace CategoryTheory.ShortComplex

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C]
  {S T : ShortComplex C} [S.HasHomology] [T.HasHomology]

/-- A native homology map is determined by the middle coordinate of its
short-complex morphism. No invertibility of endpoint maps is required. -/
theorem homologyMap_eq_of_τ₂_eq {f g : S ⟶ T} (h : f.τ₂ = g.τ₂) :
    homologyMap f = homologyMap g := by
  apply (cancel_epi S.homologyπ).1
  apply (cancel_mono T.homologyι).1
  simp only [Category.assoc, π_homologyMap_ι]
  rw [h]

end CategoryTheory.ShortComplex

namespace HomologicalComplex

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C]
  {I : Type w} {J : Type w'} {c : ComplexShape I} {d : ComplexShape J}
  (K : HomologicalComplex C d) (e : c.Embedding d) [e.IsRelIff] (j : I)
  [K.HasHomology (e.f j)] [(K.restriction e).HasHomology j]

/-- The forward image-degree homology comparison requires only the actual
outgoing crossing differential at that degree to vanish. -/
def restrictionHomologyMapOfBoundaryVanishing
    (hout : e.BoundaryLE j → K.d (e.f j) (d.next (e.f j)) = 0) :
    (K.restriction e).homology j ⟶ K.homology (e.f j) :=
  ShortComplex.homologyMap (boundaryRestrictionSCMapOut K e j hout)

/-- The reverse image-degree homology comparison requires only the actual
incoming crossing differential at that degree to vanish. -/
def restrictionHomologyInvOfBoundaryVanishing
    (hin : e.BoundaryGE j → K.d (d.prev (e.f j)) (e.f j) = 0) :
    K.homology (e.f j) ⟶ (K.restriction e).homology j :=
  ShortComplex.homologyMap (boundaryRestrictionSCMapIn K e j hin)

@[reassoc]
theorem π_restrictionHomologyMapOfBoundaryVanishing_ι
    (hout : e.BoundaryLE j → K.d (e.f j) (d.next (e.f j)) = 0) :
    (K.restriction e).homologyπ j ≫ restrictionHomologyMapOfBoundaryVanishing K e j hout ≫
        K.homologyι (e.f j) =
      (K.restriction e).iCycles j ≫ (K.restrictionXIso e rfl).hom ≫ K.pOpcycles (e.f j) :=
  ShortComplex.π_homologyMap_ι (boundaryRestrictionSCMapOut K e j hout)

@[reassoc]
theorem π_restrictionHomologyInvOfBoundaryVanishing_ι
    (hin : e.BoundaryGE j → K.d (d.prev (e.f j)) (e.f j) = 0) :
    K.homologyπ (e.f j) ≫ restrictionHomologyInvOfBoundaryVanishing K e j hin ≫
        (K.restriction e).homologyι j =
      K.iCycles (e.f j) ≫ (K.restrictionXIso e rfl).inv ≫ (K.restriction e).pOpcycles j :=
  ShortComplex.π_homologyMap_ι (boundaryRestrictionSCMapIn K e j hin)

/-- The image-degree homology comparisons compose to the source identity
under actual two-sided crossing-differential vanishing. -/
theorem restrictionHomologyMapOfBoundaryVanishing_inv
    (hout : e.BoundaryLE j → K.d (e.f j) (d.next (e.f j)) = 0)
    (hin : e.BoundaryGE j → K.d (d.prev (e.f j)) (e.f j) = 0) :
    restrictionHomologyMapOfBoundaryVanishing K e j hout ≫
        restrictionHomologyInvOfBoundaryVanishing K e j hin = 𝟙 _ := by
  change ShortComplex.homologyMap (boundaryRestrictionSCMapOut K e j hout) ≫
      ShortComplex.homologyMap (boundaryRestrictionSCMapIn K e j hin) = 𝟙 _
  have hτ :
      (boundaryRestrictionSCMapOut K e j hout ≫ boundaryRestrictionSCMapIn K e j hin).τ₂ =
        (𝟙 ((K.restriction e).sc j)).τ₂ := by
    change (K.restrictionXIso e rfl).hom ≫ (K.restrictionXIso e rfl).inv = 𝟙 _
    exact (K.restrictionXIso e rfl).hom_inv_id
  have hh := ShortComplex.homologyMap_eq_of_τ₂_eq hτ
  simpa only [ShortComplex.homologyMap_comp, ShortComplex.homologyMap_id] using hh

/-- The same native comparisons compose to the ambient degree identity. -/
theorem restrictionHomologyInvOfBoundaryVanishing_hom
    (hout : e.BoundaryLE j → K.d (e.f j) (d.next (e.f j)) = 0)
    (hin : e.BoundaryGE j → K.d (d.prev (e.f j)) (e.f j) = 0) :
    restrictionHomologyInvOfBoundaryVanishing K e j hin ≫
        restrictionHomologyMapOfBoundaryVanishing K e j hout = 𝟙 _ := by
  change ShortComplex.homologyMap (boundaryRestrictionSCMapIn K e j hin) ≫
      ShortComplex.homologyMap (boundaryRestrictionSCMapOut K e j hout) = 𝟙 _
  have hτ :
      (boundaryRestrictionSCMapIn K e j hin ≫ boundaryRestrictionSCMapOut K e j hout).τ₂ =
        (𝟙 (K.sc (e.f j))).τ₂ := by
    change (K.restrictionXIso e rfl).inv ≫ (K.restrictionXIso e rfl).hom = 𝟙 _
    exact (K.restrictionXIso e rfl).inv_hom_id
  have hh := ShortComplex.homologyMap_eq_of_τ₂_eq hτ
  simpa only [ShortComplex.homologyMap_comp, ShortComplex.homologyMap_id] using hh

/-- Actual two-sided vanishing at this image degree gives the canonical
local homology isomorphism. No statement about outside degrees is assumed. -/
def restrictionHomologyIsoOfBoundaryVanishing
    (hout : e.BoundaryLE j → K.d (e.f j) (d.next (e.f j)) = 0)
    (hin : e.BoundaryGE j → K.d (d.prev (e.f j)) (e.f j) = 0) :
    (K.restriction e).homology j ≅ K.homology (e.f j) where
  hom := restrictionHomologyMapOfBoundaryVanishing K e j hout
  inv := restrictionHomologyInvOfBoundaryVanishing K e j hin
  hom_inv_id := restrictionHomologyMapOfBoundaryVanishing_inv K e j hout hin
  inv_hom_id := restrictionHomologyInvOfBoundaryVanishing_hom K e j hout hin

/-- Actual local crossing vanishing preserves exactness at the selected
image degree. It imposes no global quasi-isomorphism condition. -/
theorem exactAt_restriction_iff_of_boundaryVanishing
    (hout : e.BoundaryLE j → K.d (e.f j) (d.next (e.f j)) = 0)
    (hin : e.BoundaryGE j → K.d (d.prev (e.f j)) (e.f j) = 0) :
    (K.restriction e).ExactAt j ↔ K.ExactAt (e.f j) := by
  rw [exactAt_iff_isZero_homology, exactAt_iff_isZero_homology]
  exact (restrictionHomologyIsoOfBoundaryVanishing K e j hout hin).isZero_iff

end HomologicalComplex
