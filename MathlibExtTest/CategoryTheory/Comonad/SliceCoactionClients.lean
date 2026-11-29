/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Author: @toskua -/

module

public import MathlibExt.CategoryTheory.Comonad.Over
public import MathlibExt.CategoryTheory.Comonad.BarResolutionAsphericity
public import MathlibExt.AlgebraicTopology.SimplicialObject.AugmentedOver
public import MathlibExt.AlgebraicTopology.SimplicialObject.ExtraDegeneracyOver
public import MathlibExtTest.CategoryTheory.Comonad.CobarClients

/-!
# Nonidentity slice maps and actual labelled counit sections

The product comonad is evaluated over the negation map on Bool. Its counit forgets the
label, while comultiplication duplicates it. A label-7 section lifts to the slice and to the
right extra degeneracy of the actual resolution. The reverse section/counit composite
changes a label. Both left and right extra-degeneracy lifts retain their underlying maps.
-/

@[expose] public section

noncomputable section

open CategoryTheory Opposite
open MathlibExtTest.CategoryTheory.Comonad.CobarClients (G)

namespace MathlibExtTest.CategoryTheory.Comonad.SliceCoactionClients

/-- A nonidentity structural map to the slice base. -/
abbrev p : Over Bool := Over.mk (↾not : Bool ⟶ Bool)

/-- The specified product-comonad counit section. -/
def s : Bool ⟶ G.obj Bool := ↾fun b => (7, b)

lemma hs : s ≫ G.ε.app Bool = 𝟙 Bool := by ext b <;> rfl

example : ((Comonad.overFunctor G Bool).obj p).hom (5, true) = false := by
  simp only [Comonad.overFunctor, CategoryTheory.comp_apply]
  rfl
example : ((Comonad.overComonad G Bool).ε.app p).left (5, true) = true := by
  rw [Comonad.overCounit_app_left]; rfl
example : ((Comonad.overComonad G Bool).δ.app p).left (5, true) = (5, 5, true) := by
  rw [Comonad.overComultiplication_app_left]; rfl
example : (Comonad.overCounitSection G Bool p s hs).left true = (7, true) := rfl

example : Comonad.overCounitSection G Bool p s hs ≫
    (Comonad.overComonad G Bool).ε.app p = 𝟙 p :=
  Comonad.overCounitSection_counit G Bool p s hs

example : (G.ε.app Bool ≫ s) (5, true) ≠ (5, true) := by
  change ((7, true) : ℕ × Bool) ≠ (5, true)
  decide

/-- The actual augmented resolution and its earned right extra degeneracy. -/
abbrev X := Comonad.resolutionAugmented G Bool
abbrev ed := Comonad.resolutionRightExtraOfCounitSection G Bool s hs

/-- The point map is negation after the canonical augmentation-point coordinate. -/
def a : X.right ⟶ Bool := eqToHom (Comonad.resolutionAugmented_point G Bool) ≫ ↾not

example : ((SimplicialObject.Augmented.overPoint X a).hom.app
    (op (SimplexCategory.mk 0))).left (5, true) = true := by
  rw [SimplicialObject.Augmented.overPoint_hom_app_left,
    Comonad.resolutionAugmented_hom_zero]
  rfl

example : (ed.overPoint a).s'.left true = (7, true) := rfl

/-- A constant augmented object provides a left extra degeneracy without extra assumptions. -/
abbrev Y := (SimplicialObject.Augmented.const (C := Type)).obj Bool
abbrev leftExtra := SimplicialObject.Augmented.ExtraDegeneracy.const Bool

def b : Y.right ⟶ Bool := ↾not

example : (leftExtra.overPoint b).s'.left true = true := rfl
example : ((leftExtra.overPoint b).homotopy.h (0 : Fin 1)).left =
    leftExtra.homotopy.h (0 : Fin 1) :=
  SimplicialObject.Augmented.ExtraDegeneracy.overPoint_homotopy_h_left leftExtra b 0

end MathlibExtTest.CategoryTheory.Comonad.SliceCoactionClients
