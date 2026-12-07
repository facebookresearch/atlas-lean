/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Monoidal.LocalBimonImage
public import Mathlib.CategoryTheory.Monoidal.Hopf_

/-!
# Hopf images through local tensor comparisons

The native bimonoid image receives the functor image of the original
antipode. Tensor naturality and the actual square and unit comparisons
prove both convolution inverse laws. The native Hopf consequences and
antipode naturality then apply to this constructed structure.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open Functor.LaxMonoidal

universe uC vC uD vD

namespace CategoryTheory.Hopf.LocalImage

variable {C : Type uC} [Category.{vC} C] [MonoidalCategory C] [BraidedCategory C]
  {D : Type uD} [Category.{vD} D] [MonoidalCategory D] [BraidedCategory D]
  (F : C ⥤ D) [F.LaxMonoidal] [F.LaxBraided] [IsIso (ε F)]
  (X : C) [HopfObj X] [IsIso (μ F X X)] [IsIso (μ F X (X ⊗ X))]

local instance imageBimonObj : BimonObj (F.obj X) :=
  inferInstanceAs (BimonObj ((Bimon.LocalImage.object F (Bimon.mk' X)).X.X))

/-- The actual received antipode is the functor image of the original endomorphism. -/
def antipode : F.obj X ⟶ F.obj X := F.map (HopfObj.antipode (X := X))

/-- The native left convolution inverse law is preserved by the actual local comparison. -/
theorem antipode_left :
    ComonObj.comul (X := F.obj X) ≫ antipode F X ▷ F.obj X ≫ MonObj.mul (X := F.obj X) =
      ComonObj.counit (X := F.obj X) ≫ MonObj.one (X := F.obj X) := by
  let s := HopfObj.antipode (X := X)
  have hμ := Functor.LaxMonoidal.μ_natural F s (𝟙 X)
  simp only [Functor.map_id] at hμ
  rw [Bimon.LocalImage.object_mul F (Bimon.mk' X),
    Bimon.LocalImage.object_one F (Bimon.mk' X), ← tensorHom_id]
  change ComonObj.comul (X := F.obj X) ≫ (F.map s ⊗ₘ 𝟙 (F.obj X)) ≫
      μ F X X ≫ F.map (MonObj.mul (X := X)) = _
  calc
    _ = ComonObj.comul (X := F.obj X) ≫ μ F X X ≫
        F.map (s ⊗ₘ 𝟙 X) ≫ F.map (MonObj.mul (X := X)) := by
      simpa only [Category.assoc] using
        congrArg (fun f => ComonObj.comul (X := F.obj X) ≫ f ≫
          F.map (MonObj.mul (X := X))) hμ
    _ = F.map (ComonObj.comul (X := X)) ≫ F.map (s ⊗ₘ 𝟙 X) ≫
        F.map (MonObj.mul (X := X)) := by
      rw [Bimon.LocalImage.object_comul_tensorator_assoc F (Bimon.mk' X)]
    _ = F.map (ComonObj.comul (X := X) ≫ s ▷ X ≫ MonObj.mul (X := X)) := by
      simp only [Functor.map_comp, tensorHom_id, Category.assoc]
    _ = F.map (ComonObj.counit (X := X) ≫ MonObj.one (X := X)) := by
      rw [HopfObj.antipode_left]
    _ = ComonObj.counit (X := F.obj X) ≫ ε F ≫ F.map (MonObj.one (X := X)) := by
      rw [Bimon.LocalImage.object_counit_unitMap_assoc F (Bimon.mk' X)]
      exact F.map_comp _ _

/-- The native right convolution inverse law retains the original coproduct and multiplication. -/
theorem antipode_right :
    ComonObj.comul (X := F.obj X) ≫ F.obj X ◁ antipode F X ≫ MonObj.mul (X := F.obj X) =
      ComonObj.counit (X := F.obj X) ≫ MonObj.one (X := F.obj X) := by
  let s := HopfObj.antipode (X := X)
  have hμ := Functor.LaxMonoidal.μ_natural F (𝟙 X) s
  simp only [Functor.map_id] at hμ
  rw [Bimon.LocalImage.object_mul F (Bimon.mk' X),
    Bimon.LocalImage.object_one F (Bimon.mk' X), ← id_tensorHom]
  change ComonObj.comul (X := F.obj X) ≫ (𝟙 (F.obj X) ⊗ₘ F.map s) ≫
      μ F X X ≫ F.map (MonObj.mul (X := X)) = _
  calc
    _ = ComonObj.comul (X := F.obj X) ≫ μ F X X ≫
        F.map (𝟙 X ⊗ₘ s) ≫ F.map (MonObj.mul (X := X)) := by
      simpa only [Category.assoc] using
        congrArg (fun f => ComonObj.comul (X := F.obj X) ≫ f ≫
          F.map (MonObj.mul (X := X))) hμ
    _ = F.map (ComonObj.comul (X := X)) ≫ F.map (𝟙 X ⊗ₘ s) ≫
        F.map (MonObj.mul (X := X)) := by
      rw [Bimon.LocalImage.object_comul_tensorator_assoc F (Bimon.mk' X)]
    _ = F.map (ComonObj.comul (X := X) ≫ X ◁ s ≫ MonObj.mul (X := X)) := by
      simp only [Functor.map_comp, id_tensorHom, Category.assoc]
    _ = F.map (ComonObj.counit (X := X) ≫ MonObj.one (X := X)) := by
      rw [HopfObj.antipode_right]
    _ = ComonObj.counit (X := F.obj X) ≫ ε F ≫ F.map (MonObj.one (X := X)) := by
      rw [Bimon.LocalImage.object_counit_unitMap_assoc F (Bimon.mk' X)]
      exact F.map_comp _ _

/-- The constructed Hopf structure extends the native received bimonoid. -/
def hopfObj : HopfObj (F.obj X) where
  toBimonObj := imageBimonObj F X
  antipode := antipode F X
  antipode_left := antipode_left F X
  antipode_right := antipode_right F X

/-- The actual native Hopf object received from a source Hopf monoid. -/
def object : Hopf D :=
  letI := hopfObj F X
  { X := F.obj X }

/-- The received Hopf object retains the original functor carrier. -/
@[simp] theorem object_carrier : (object F X).X = F.obj X := rfl

/-- The actual received antipode is the original mapped antipode. -/
@[simp] theorem object_antipode :
    letI := hopfObj F X
    HopfObj.antipode (X := F.obj X) = F.map (HopfObj.antipode (X := X)) := rfl

/-- The received antipode preserves the actual unit. -/
theorem object_one_antipode :
    letI := hopfObj F X
    MonObj.one (X := F.obj X) ≫ HopfObj.antipode (X := F.obj X) = MonObj.one (X := F.obj X) :=
  HopfObj.one_antipode _

/-- The received antipode preserves the actual counit. -/
theorem object_antipode_counit :
    letI := hopfObj F X
    HopfObj.antipode (X := F.obj X) ≫ ComonObj.counit (X := F.obj X) =
      ComonObj.counit (X := F.obj X) := HopfObj.antipode_counit _

/-- The actual received antipode reverses multiplication through the native braiding. -/
theorem object_mul_antipode :
    letI := hopfObj F X
    MonObj.mul (X := F.obj X) ≫ HopfObj.antipode (X := F.obj X) =
      (HopfObj.antipode (X := F.obj X) ⊗ₘ HopfObj.antipode (X := F.obj X)) ≫
        (β_ (F.obj X) (F.obj X)).hom ≫ MonObj.mul (X := F.obj X) := HopfObj.mul_antipode _

/-- The actual received antipode reverses the coproduct through the same native braiding. -/
theorem object_antipode_comul :
    letI := hopfObj F X
    HopfObj.antipode (X := F.obj X) ≫ ComonObj.comul (X := F.obj X) =
      ComonObj.comul (X := F.obj X) ≫ (β_ (F.obj X) (F.obj X)).hom ≫
        (HopfObj.antipode (X := F.obj X) ⊗ₘ HopfObj.antipode (X := F.obj X)) :=
  HopfObj.antipode_comul _

variable {X} {Y : C} [HopfObj Y]

/-- A source bimonoid map gives the actual antipode naturality square after applying the functor. -/
@[reassoc]
theorem antipode_naturality (f : X ⟶ Y) [IsBimonHom f] :
    F.map f ≫ F.map (HopfObj.antipode (X := Y)) =
      F.map (HopfObj.antipode (X := X)) ≫ F.map f := by
  rw [← F.map_comp, HopfObj.hom_antipode, F.map_comp]

end CategoryTheory.Hopf.LocalImage
