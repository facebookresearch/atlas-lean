/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.Embedding.BoundaryVanishing
public import MathlibExt.Algebra.Homology.Embedding.StupidTruncInclusion

/-!
# Comparison maps from actual boundary vanishing

The native extension of the restriction maps to the original complex
when its outgoing crossing differentials vanish. The opposite comparison
uses incoming vanishing and is the existing native lift of the restriction
identity. The native component maps are unchanged; neither construction
requires geometric closure of the image.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v w w'

namespace HomologicalComplex

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C] [HasZeroObject C]
  {I : Type w} {J : Type w'} {c : ComplexShape I} {d : ComplexShape J}
  (K : HomologicalComplex C d) (e : c.Embedding d) [e.IsRelIff]

/-- The existing native inclusion components commute with the actual
ambient differential under outgoing crossing-differential vanishing. -/
@[reassoc]
theorem ιStupidTruncf_comm_of_boundaryVanishing
    (hout : ∀ j, e.BoundaryLE j → K.d (e.f j) (d.next (e.f j)) = 0)
    (i' j' : J) (hij : d.Rel i' j') :
    K.ιStupidTruncf e i' ≫ K.d i' j' =
      (K.stupidTrunc e).d i' j' ≫ K.ιStupidTruncf e j' := by
  classical
  by_cases hi : ∃ i, e.f i = i'
  · obtain ⟨i, rfl⟩ := hi
    by_cases hj : ∃ j, e.f j = j'
    · obtain ⟨j, rfl⟩ := hj
      rw [ιStupidTruncf_eq, ιStupidTruncf_eq,
        (K.restriction e).extend_d_eq e rfl rfl]
      simp [stupidTrunc, Category.assoc]
    · have hd : K.d (e.f i) j' = 0 :=
        (outgoingBoundaryVanishing_iff_crossing K e).1 hout i j' hij
          (by simpa only [not_exists] using hj)
      have hz : (K.stupidTrunc e).d (e.f i) j' = 0 :=
        (K.isZero_stupidTrunc_X e j' (by simpa only [not_exists] using hj)).eq_of_tgt _ _
      rw [hd, hz, comp_zero, zero_comp]
  · exact (K.isZero_stupidTrunc_X e i' (by simpa only [not_exists] using hi)).eq_of_src _ _

/-- Extend the native restriction and include it using the original
native component maps, with actual outgoing vanishing as hypothesis. -/
def ιStupidTruncOfBoundaryVanishing
    (hout : ∀ j, e.BoundaryLE j → K.d (e.f j) (d.next (e.f j)) = 0) :
    K.stupidTrunc e ⟶ K where
  f := K.ιStupidTruncf e
  comm' i' j' hij := ιStupidTruncf_comm_of_boundaryVanishing K e hout i' j' hij

/-- The incoming comparison is exactly the native `liftExtend` of the
restriction identity, with its native `HasLift` hypothesis obtained from
actual incoming differential vanishing. -/
def πStupidTruncOfBoundaryVanishing
    (hin : ∀ j, e.BoundaryGE j → K.d (d.prev (e.f j)) (e.f j) = 0) :
    K ⟶ K.stupidTrunc e :=
  e.liftExtend (𝟙 (K.restriction e)) ((incomingBoundaryVanishing_iff_hasLift K e).1 hin)

@[simp]
theorem ιStupidTruncOfBoundaryVanishing_f
    (hout : ∀ j, e.BoundaryLE j → K.d (e.f j) (d.next (e.f j)) = 0) (i' : J) :
    (ιStupidTruncOfBoundaryVanishing K e hout).f i' = K.ιStupidTruncf e i' := rfl

@[reassoc]
theorem ιStupidTruncOfBoundaryVanishing_f_image
    (hout : ∀ j, e.BoundaryLE j → K.d (e.f j) (d.next (e.f j)) = 0)
    (i : I) :
    (ιStupidTruncOfBoundaryVanishing K e hout).f (e.f i) =
      (K.stupidTruncXIso e (i := i) rfl).hom := by
  rw [ιStupidTruncOfBoundaryVanishing_f, ιStupidTruncf_eq, stupidTruncXIso_rfl]

@[reassoc]
theorem πStupidTruncOfBoundaryVanishing_f_image
    (hin : ∀ j, e.BoundaryGE j → K.d (d.prev (e.f j)) (e.f j) = 0)
    (i : I) :
    (πStupidTruncOfBoundaryVanishing K e hin).f (e.f i) =
      (K.stupidTruncXIso e (i := i) rfl).inv := by
  rw [πStupidTruncOfBoundaryVanishing, e.liftExtend_f _ _ rfl]
  simp [stupidTruncXIso_rfl, restrictionXIso]

theorem ιStupidTruncOfBoundaryVanishing_f_outside
    (hout : ∀ j, e.BoundaryLE j → K.d (e.f j) (d.next (e.f j)) = 0)
    (i' : J) (hi : ∀ i, e.f i ≠ i') :
    (ιStupidTruncOfBoundaryVanishing K e hout).f i' = 0 := by
  simp only [ιStupidTruncOfBoundaryVanishing_f, ιStupidTruncf,
    dite_eq_right (not_exists.mpr hi)]

theorem πStupidTruncOfBoundaryVanishing_f_outside
    (hin : ∀ j, e.BoundaryGE j → K.d (d.prev (e.f j)) (e.f j) = 0)
    (i' : J) (hi : ∀ i, e.f i ≠ i') :
    (πStupidTruncOfBoundaryVanishing K e hin).f i' = 0 :=
  (K.isZero_stupidTrunc_X e i' hi).eq_of_tgt _ _

/-- The incoming and outgoing comparisons split the native restriction
extended by zero. Their opposite composite is an ambient projector. -/
@[reassoc]
theorem ιStupidTruncOfBoundaryVanishing_π
    (hout : ∀ j, e.BoundaryLE j → K.d (e.f j) (d.next (e.f j)) = 0)
    (hin : ∀ j, e.BoundaryGE j → K.d (d.prev (e.f j)) (e.f j) = 0) :
    ιStupidTruncOfBoundaryVanishing K e hout ≫
        πStupidTruncOfBoundaryVanishing K e hin = 𝟙 (K.stupidTrunc e) := by
  classical
  ext i'
  by_cases hi : ∃ i, e.f i = i'
  · obtain ⟨i, rfl⟩ := hi
    simp only [comp_f, id_f, ιStupidTruncOfBoundaryVanishing_f_image,
      πStupidTruncOfBoundaryVanishing_f_image, Iso.hom_inv_id]
  · exact (K.isZero_stupidTrunc_X e i' (by simpa only [not_exists] using hi)).eq_of_src _ _

/-- The actual boundary-vanishing comparisons define an idempotent on
the ambient complex, without imposing vanishing outside the image. -/
theorem boundaryVanishing_projector_idempotent
    (hout : ∀ j, e.BoundaryLE j → K.d (e.f j) (d.next (e.f j)) = 0)
    (hin : ∀ j, e.BoundaryGE j → K.d (d.prev (e.f j)) (e.f j) = 0) :
    (πStupidTruncOfBoundaryVanishing K e hin ≫ ιStupidTruncOfBoundaryVanishing K e hout) ≫
        (πStupidTruncOfBoundaryVanishing K e hin ≫ ιStupidTruncOfBoundaryVanishing K e hout) =
      πStupidTruncOfBoundaryVanishing K e hin ≫ ιStupidTruncOfBoundaryVanishing K e hout := by
  simp only [Category.assoc, ιStupidTruncOfBoundaryVanishing_π_assoc, Category.id_comp]

end HomologicalComplex
