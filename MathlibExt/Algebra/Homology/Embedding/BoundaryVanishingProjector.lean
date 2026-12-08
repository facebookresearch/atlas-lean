/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.Embedding.BoundaryVanishingImageHomology

/-!
# The native projector from actual two-sided boundary vanishing

The two native-component comparison maps split the extended restriction.
Their ambient composite is the identity on represented terms and zero on
outside terms. On homology it is the identity at image degrees where the
two actual local vanishing conditions hold, and zero at outside degrees.
Outside homology may be nonzero.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v w w'

namespace HomologicalComplex

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C] [HasZeroObject C]
  {I : Type w} {J : Type w'} {c : ComplexShape I} {d : ComplexShape J}
  (K : HomologicalComplex C d) (e : c.Embedding d) [e.IsRelIff]
  (hout : ∀ j, e.BoundaryLE j → K.d (e.f j) (d.next (e.f j)) = 0)
  (hin : ∀ j, e.BoundaryGE j → K.d (d.prev (e.f j)) (e.f j) = 0)

/-- The ambient projector factors through the original native zero
extension of the restriction. -/
def boundaryVanishingProjector : K ⟶ K :=
  πStupidTruncOfBoundaryVanishing K e hin ≫ ιStupidTruncOfBoundaryVanishing K e hout

theorem boundaryVanishingProjector_idempotent :
    boundaryVanishingProjector K e hout hin ≫ boundaryVanishingProjector K e hout hin =
      boundaryVanishingProjector K e hout hin :=
  boundaryVanishing_projector_idempotent K e hout hin

@[simp]
theorem boundaryVanishingProjector_f_image (j : I) :
    (boundaryVanishingProjector K e hout hin).f (e.f j) = 𝟙 (K.X (e.f j)) := by
  simp only [boundaryVanishingProjector, comp_f, πStupidTruncOfBoundaryVanishing_f_image,
    ιStupidTruncOfBoundaryVanishing_f_image, Iso.inv_hom_id]

theorem boundaryVanishingProjector_f_outside (j' : J) (hj' : ∀ j, e.f j ≠ j') :
    (boundaryVanishingProjector K e hout hin).f j' = 0 := by
  rw [boundaryVanishingProjector, comp_f, πStupidTruncOfBoundaryVanishing_f_outside K e hin j' hj',
    zero_comp]

/-- The induced native homology projector is idempotent at every degree
where the ambient homology exists. -/
theorem homologyMap_boundaryVanishingProjector_idempotent
    (j' : J) [K.HasHomology j'] :
    homologyMap (boundaryVanishingProjector K e hout hin) j' ≫
        homologyMap (boundaryVanishingProjector K e hout hin) j' =
      homologyMap (boundaryVanishingProjector K e hout hin) j' := by
  rw [← homologyMap_comp, boundaryVanishingProjector_idempotent]

/-- At a represented degree the actual incoming and outgoing homology
comparisons are inverse, so the ambient homology projector is the identity. -/
theorem homologyMap_boundaryVanishingProjector_image
    (j : I) [K.HasHomology (e.f j)] [(K.restriction e).HasHomology j]
    [(K.stupidTrunc e).HasHomology (e.f j)] :
    homologyMap (boundaryVanishingProjector K e hout hin) (e.f j) = 𝟙 _ := by
  rw [boundaryVanishingProjector, homologyMap_comp,
    ← homologyMap_πStupidTruncOfBoundaryVanishing K e j hin,
    homologyMap_ιStupidTruncOfBoundaryVanishing K e j hout]
  simp only [Category.assoc, Iso.inv_hom_id_assoc,
    restrictionHomologyInvOfBoundaryVanishing_hom]

/-- The ambient homology projector vanishes outside the image even when
the ambient homology object at that degree is nonzero. -/
theorem homologyMap_boundaryVanishingProjector_outside
    (j' : J) (hj' : ∀ j, e.f j ≠ j') [K.HasHomology j'] :
    homologyMap (boundaryVanishingProjector K e hout hin) j' = 0 := by
  have hτ :
      ((shortComplexFunctor C d j').map (boundaryVanishingProjector K e hout hin)).τ₂ =
        ((shortComplexFunctor C d j').map (0 : K ⟶ K)).τ₂ := by
    change (boundaryVanishingProjector K e hout hin).f j' = (0 : K ⟶ K).f j'
    simpa only [zero_f] using boundaryVanishingProjector_f_outside K e hout hin j' hj'
  have hh := ShortComplex.homologyMap_eq_of_τ₂_eq hτ
  change homologyMap (boundaryVanishingProjector K e hout hin) j' = homologyMap (0 : K ⟶ K) j' at hh
  simpa only [homologyMap_zero] using hh

end HomologicalComplex
