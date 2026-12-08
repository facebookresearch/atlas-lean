/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.Embedding.BoundaryVanishing
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex

/-!
# Local short-complex comparison at an image degree

The native restriction short complex maps to the ambient short complex
when the outgoing crossing differential at the selected degree vanishes.
The reverse map uses incoming vanishing. Endpoint maps are the existing
restriction component isomorphisms when the corresponding neighbor lies
in the image, and zero maps at a boundary. Outside objects may be nonzero.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v w w'

namespace HomologicalComplex

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C]
  {I : Type w} {J : Type w'} {c : ComplexShape I} {d : ComplexShape J}
  (K : HomologicalComplex C d) (e : c.Embedding d) [e.IsRelIff] (j : I)

/-- The native short-complex comparison uses actual outgoing vanishing
only at this image degree. It assumes no global closure condition. -/
def boundaryRestrictionSCMapOut
    (hout : e.BoundaryLE j → K.d (e.f j) (d.next (e.f j)) = 0) :
    (K.restriction e).sc j ⟶ K.sc (e.f j) where
  τ₁ := by
    classical
    exact if hb : e.BoundaryGE j then 0 else
      (K.restrictionXIso e (e.prev_f_of_not_boundaryGE rfl hb).symm).hom
  τ₂ := (K.restrictionXIso e rfl).hom
  τ₃ := by
    classical
    exact if hb : e.BoundaryLE j then 0 else
      (K.restrictionXIso e (e.next_f_of_not_boundaryLE rfl hb).symm).hom
  comm₁₂ := by
    classical
    by_cases hb : e.BoundaryGE j
    · simp only [dif_pos hb]
      change 0 ≫ K.d (d.prev (e.f j)) (e.f j) =
        (K.restriction e).d (c.prev j) j ≫ (K.restrictionXIso e rfl).hom
      rw [restriction_d_prev_eq_zero_of_boundaryGE K e j hb, zero_comp, zero_comp]
    · simp only [dif_neg hb]
      change (K.restrictionXIso e (e.prev_f_of_not_boundaryGE rfl hb).symm).hom ≫
          K.d (d.prev (e.f j)) (e.f j) =
        (K.restriction e).d (c.prev j) j ≫ (K.restrictionXIso e rfl).hom
      rw [K.restriction_d_eq e (e.prev_f_of_not_boundaryGE rfl hb).symm rfl]
      simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  comm₂₃ := by
    classical
    by_cases hb : e.BoundaryLE j
    · simp only [dif_pos hb]
      change (K.restrictionXIso e rfl).hom ≫ K.d (e.f j) (d.next (e.f j)) =
        (K.restriction e).d j (c.next j) ≫ 0
      rw [hout hb, comp_zero, comp_zero]
    · simp only [dif_neg hb]
      change (K.restrictionXIso e rfl).hom ≫ K.d (e.f j) (d.next (e.f j)) =
        (K.restriction e).d j (c.next j) ≫
          (K.restrictionXIso e (e.next_f_of_not_boundaryLE rfl hb).symm).hom
      rw [K.restriction_d_eq e rfl (e.next_f_of_not_boundaryLE rfl hb).symm]
      simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- The reverse local native short-complex comparison uses actual incoming
vanishing only at this image degree. -/
def boundaryRestrictionSCMapIn
    (hin : e.BoundaryGE j → K.d (d.prev (e.f j)) (e.f j) = 0) :
    K.sc (e.f j) ⟶ (K.restriction e).sc j where
  τ₁ := by
    classical
    exact if hb : e.BoundaryGE j then 0 else
      (K.restrictionXIso e (e.prev_f_of_not_boundaryGE rfl hb).symm).inv
  τ₂ := (K.restrictionXIso e rfl).inv
  τ₃ := by
    classical
    exact if hb : e.BoundaryLE j then 0 else
      (K.restrictionXIso e (e.next_f_of_not_boundaryLE rfl hb).symm).inv
  comm₁₂ := by
    classical
    by_cases hb : e.BoundaryGE j
    · simp only [dif_pos hb]
      change 0 ≫ (K.restriction e).d (c.prev j) j =
        K.d (d.prev (e.f j)) (e.f j) ≫ (K.restrictionXIso e rfl).inv
      rw [hin hb, zero_comp, zero_comp]
    · simp only [dif_neg hb]
      change (K.restrictionXIso e (e.prev_f_of_not_boundaryGE rfl hb).symm).inv ≫
          (K.restriction e).d (c.prev j) j =
        K.d (d.prev (e.f j)) (e.f j) ≫ (K.restrictionXIso e rfl).inv
      rw [K.restriction_d_eq e (e.prev_f_of_not_boundaryGE rfl hb).symm rfl]
      simp only [Category.assoc, Iso.inv_hom_id_assoc]
  comm₂₃ := by
    classical
    by_cases hb : e.BoundaryLE j
    · simp only [dif_pos hb]
      change (K.restrictionXIso e rfl).inv ≫ (K.restriction e).d j (c.next j) =
        K.d (e.f j) (d.next (e.f j)) ≫ 0
      rw [restriction_d_next_eq_zero_of_boundaryLE K e j hb, comp_zero, comp_zero]
    · simp only [dif_neg hb]
      change (K.restrictionXIso e rfl).inv ≫ (K.restriction e).d j (c.next j) =
        K.d (e.f j) (d.next (e.f j)) ≫
          (K.restrictionXIso e (e.next_f_of_not_boundaryLE rfl hb).symm).inv
      rw [K.restriction_d_eq e rfl (e.next_f_of_not_boundaryLE rfl hb).symm]
      simp only [Category.assoc, Iso.inv_hom_id_assoc]

@[simp]
theorem boundaryRestrictionSCMapOut_τ₂
    (hout : e.BoundaryLE j → K.d (e.f j) (d.next (e.f j)) = 0) :
    (boundaryRestrictionSCMapOut K e j hout).τ₂ = (K.restrictionXIso e rfl).hom := rfl

@[simp]
theorem boundaryRestrictionSCMapIn_τ₂
    (hin : e.BoundaryGE j → K.d (d.prev (e.f j)) (e.f j) = 0) :
    (boundaryRestrictionSCMapIn K e j hin).τ₂ = (K.restrictionXIso e rfl).inv := rfl

end HomologicalComplex
