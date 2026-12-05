/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.Tangent
public import MathlibExt.CategoryTheory.Monoidal.Closed.InternalHomInterchange

/-!
# The flip of the second tangent object

For a pointed closed object `D` in a Cartesian monoidal category, the two maps `T²M ⟶ TM`
are evaluation at zero in either copy of `D`. The internal-Hom interchange gives a natural
involution on `T²M`; it exchanges these two maps. No assumption about a subobject of `D ⊗ D`
is needed for the flip.
-/

@[expose] public section

noncomputable section

namespace CategoryTheory.PointedTangent

open Category MonoidalCategory CartesianMonoidalCategory MonoidalClosed

attribute [local instance] BraidedCategory.ofCartesianMonoidalCategory

universe v u

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]
  {D : C} [Closed D] (zero : 𝟙_ C ⟶ D)

/-- Evaluation at `zero` in the outer copy of `D` gives `T²M ⟶ TM`, naturally in `M`. -/
def outerProjection : ihom D ⋙ ihom D ⟶ ihom D :=
  Functor.whiskerLeft (ihom D) (projection zero)

/-- Evaluation at `zero` in the inner copy of `D` gives `T²M ⟶ TM`, naturally in `M`. -/
def innerProjection : ihom D ⋙ ihom D ⟶ ihom D :=
  Functor.whiskerRight (projection zero) (ihom D)

/-- The natural flip of `T² = ihom D ⋙ ihom D` exchanges the two `D` coordinates. It is induced
by the Cartesian symmetry, and requires only that `D` be closed. -/
abbrev flip (D : C) [Closed D] : ihom D ⋙ ihom D ≅ ihom D ⋙ ihom D := ihomInterchange D D

/-- The two directions of the flip agree: the symmetry of `D ⊗ D` is its own inverse. -/
theorem flip_hom_eq_inv (M : C) : (flip D).hom.app M = (flip D).inv.app M := by
  apply uncurry_injective
  apply uncurry_injective
  have hf := ihomInterchange_hom_uncurry D D (𝟙 ((ihom D).obj ((ihom D).obj M)))
  have hi := ihomInterchange_inv_uncurry D D (𝟙 ((ihom D).obj ((ihom D).obj M)))
  simp only [Category.id_comp] at hf hi
  rw [hf, hi, ← SymmetricCategory.braiding_swap_eq_inv_braiding]

/-- Applying the flip twice is the identity. -/
@[reassoc (attr := simp)]
theorem flip_sq (M : C) : (flip D).hom.app M ≫ (flip D).hom.app M = 𝟙 _ := by
  calc
    _ = (flip D).hom.app M ≫ (flip D).inv.app M :=
      congrArg (fun e ↦ (flip D).hom.app M ≫ e) (flip_hom_eq_inv M)
    _ = _ := Iso.hom_inv_id_app _ _

/-- The flip followed by outer evaluation at `zero` is inner evaluation at `zero`. -/
@[reassoc (attr := simp)]
theorem flip_outerProjection (M : C) :
    (flip D).hom.app M ≫ (outerProjection zero).app M = (innerProjection zero).app M := by
  let TT := (ihom D).obj ((ihom D).obj M)
  change (flip D).hom.app M ≫ (projection zero).app ((ihom D).obj M) =
    (ihom D).map ((projection zero).app M)
  apply uncurry_injective
  rw [comp_projection, uncurry_natural_left]
  have h := ihomInterchange_hom_uncurry D D (𝟙 TT)
  rw [Category.id_comp] at h
  rw [h]
  have hm := uncurry_natural_right (𝟙 TT) ((projection zero).app M)
  rw [Category.id_comp] at hm
  rw [hm, comp_projection]
  simp only [← Category.assoc]
  congr 1
  simp only [Category.assoc]
  change D ◁ zeroAt zero TT ≫ (α_ D D TT).inv ≫ (β_ D D).inv ▷ TT ≫ (α_ D D TT).hom =
    zeroAt zero (D ⊗ TT)
  apply CartesianMonoidalCategory.hom_ext
  · simp [zeroAt, Category.assoc]
  · apply CartesianMonoidalCategory.hom_ext <;> simp [zeroAt, Category.assoc]

/-- The flip followed by inner evaluation at `zero` is outer evaluation at `zero`. -/
@[reassoc (attr := simp)]
theorem flip_innerProjection (M : C) :
    (flip D).hom.app M ≫ (innerProjection zero).app M = (outerProjection zero).app M := by
  rw [← flip_outerProjection zero M, flip_sq_assoc]

end CategoryTheory.PointedTangent
