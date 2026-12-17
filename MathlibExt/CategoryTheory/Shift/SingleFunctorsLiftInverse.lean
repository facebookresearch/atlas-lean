/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.CategoryTheory.Shift.SingleFunctorsLift
public import Mathlib.CategoryTheory.Shift.ShiftedHom

/-!
# The inverse projection law for the native singleton lift

The native singleton lift has a projection law for its forward shift
isomorphism. The inverse is the original inverse shift conjugated by the
two supplied native lift charts. This follows from the existing
`liftPostcompIso` and preserves the actual lift data.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Functor

universe uC vC uD vD uE vE uM

namespace CategoryTheory.SingleFunctors

variable {C : Type uC} [Category.{vC} C]
  {D : Type uD} [Category.{vD} D]
  {E : Type uE} [Category.{vE} E]
  {M : Type uM} [AddMonoid M] [HasShift D M] [HasShift E M]
  (F : SingleFunctors C E M) (G : D ⥤ E) [G.CommShift M] [G.Full] [G.Faithful]
  (Φ : M → C ⥤ D) (hΦ : ∀ a, Φ a ⋙ G ≅ F.functor a)

/-- The inverse native lift shift is the original inverse singleton shift
with the actual two lift charts, after mapping as a shifted morphism. -/
@[reassoc]
theorem map_lift_shiftIso_inv_app (m a b : M) (hab : m + a = b) (X : C) :
    ShiftedHom.map (((lift F G Φ hΦ).shiftIso m a b hab).inv.app X) G =
      (hΦ a).hom.app X ≫ (F.shiftIso m a b hab).inv.app X ≫
        ((hΦ b).inv.app X)⟦m⟧' := by
  let L := lift F G Φ hΦ
  let e : L.postcomp G ≅ F := liftPostcompIso F G Φ hΦ
  have hc : ((L.postcomp G).shiftIso m a b hab).hom.app X ≫ (hΦ a).hom.app X =
      ((hΦ b).hom.app X)⟦m⟧' ≫ (F.shiftIso m a b hab).hom.app X := by
    simpa [e, liftPostcompIso, SingleFunctors.isoMk] using
      congr_app (e.hom.comm m a b hab) X
  have hs : ((L.postcomp G).shiftIso m a b hab).inv.app X =
      ShiftedHom.map ((L.shiftIso m a b hab).inv.app X) G := by
    simp only [postcomp_shiftIso_inv_app, ShiftedHom.map]
  change ShiftedHom.map ((L.shiftIso m a b hab).inv.app X) G = _
  rw [← hs]
  apply (cancel_epi (((L.postcomp G).shiftIso m a b hab).hom.app X)).1
  simp only [Category.assoc, Iso.hom_inv_id_app]
  rw [reassoc_of% hc]
  simp only [Category.assoc, Iso.hom_inv_id_app, Iso.hom_inv_id_app_assoc, Category.id_comp,
    Category.comp_id, ← Functor.map_comp, Functor.map_id]

end CategoryTheory.SingleFunctors
