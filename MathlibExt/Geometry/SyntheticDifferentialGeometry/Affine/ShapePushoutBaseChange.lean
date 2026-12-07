/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.SyntheticDifferentialGeometry.Affine.ReductionPresheaf

/-!
# Base change of affine maps inverted by infinitesimal shape

At a reduced test algebra, maps out of an algebra pushout are compatible pairs of maps out of
its two factors. If restriction along one of the original arrows is bijective at each such
stage, every point on the opposite factor extends uniquely to the pushout. Thus shape inverts
the Yoneda map of the opposite of the corresponding pushout inclusion.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CommAlgCat Opposite

namespace SyntheticDifferentialGeometry.Affine

universe w

/-- If shape inverts the opposite Yoneda map of `f : A ⟶ B`, it also inverts the opposite
Yoneda map of `C ⟶ B ⨿[A] C` for any `g : A ⟶ C`. Both maps are evaluated on the actual
nilradical reductions of the test algebras. -/
theorem isIso_shapeMap_uliftYoneda_pushout_inr {A B C : CommAlgCat.{0} ℝ}
    (f : A ⟶ B) (g : A ⟶ C)
    (hf : IsIso (infinitesimalShape.map (uliftYoneda.{w}.map f.op))) :
    IsIso (infinitesimalShape.map (uliftYoneda.{w}.map (pushout.inr f g).op)) := by
  let := hf
  rw [NatTrans.isIso_iff_isIso_app]
  intro U
  let T := (reductionFunctor ℝ).obj U.unop.unop
  let α := (infinitesimalShape.map (uliftYoneda.{w}.map f.op)).app U
  have hα : IsIso α := inferInstance
  obtain ⟨hinj, hsurj⟩ := (isIso_iff_bijective α).mp hα
  apply (isIso_iff_bijective _).mpr
  constructor
  · intro x y h
    have hr : pushout.inr f g ≫ x.down.unop = pushout.inr f g ≫ y.down.unop :=
      congrArg (fun a ↦ a.down.unop) h
    apply ULift.ext
    apply Quiver.Hom.unop_inj
    apply pushout.hom_ext
    · have hl : α (ULift.up (pushout.inl f g ≫ x.down.unop).op) =
          α (ULift.up (pushout.inl f g ≫ y.down.unop).op) := by
        change ULift.up (f ≫ pushout.inl f g ≫ x.down.unop).op =
          ULift.up (f ≫ pushout.inl f g ≫ y.down.unop).op
        have hleg (z : pushout f g ⟶ T) :
            f ≫ pushout.inl f g ≫ z = g ≫ pushout.inr f g ≫ z := by
          rw [← Category.assoc, ← Category.assoc, pushout.condition]
        rw [hleg, hleg, hr]
      exact congrArg (fun a ↦ a.down.unop) (hinj hl)
    · exact hr
  · intro c
    let k : C ⟶ T := c.down.unop
    obtain ⟨b, hb⟩ := hsurj (ULift.up (g ≫ k).op)
    have compat : f ≫ b.down.unop = g ≫ k := congrArg (fun a ↦ a.down.unop) hb
    refine ⟨ULift.up (pushout.desc b.down.unop k compat).op, ?_⟩
    apply ULift.ext
    apply Quiver.Hom.unop_inj
    exact pushout.inr_desc _ _ _

end SyntheticDifferentialGeometry.Affine
