/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
import MathlibExt.CategoryTheory.Monoidal.Closed.InternalCurryingSourceNaturality
import MathlibExt.CategoryTheory.Monoidal.Closed.InternalCurrying
import Mathlib.CategoryTheory.Monoidal.Closed.InternalCurrying
import Mathlib.CategoryTheory.Monoidal.Cartesian.Basic

/-!
# Whole internal currying under the actual three parameter isomorphisms

The original two source naturality maps and target naturality prove the
full parameter-change formula. The product arrow is the tensor of the
two actual source inverses.
-/

noncomputable section
universe u v
open CategoryTheory Category MonoidalCategory MonoidalClosed CartesianMonoidalCategory
open scoped MonoidalCategory

namespace CategoryTheory.MonoidalClosedComparison
variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [MonoidalClosed C]

/-- Whole internal currying retains both source parameter inverses and the original target map. -/
theorem currying_isoConjugate {A A' B B' X X' : C}
    (a : A ≅ A') (b : B ≅ B') (x : X ≅ X') :
    (ihomCurryIso A B X).hom ≫ (pre b.inv).app ((ihom A).obj X) ≫
        (ihom B').map ((pre a.inv).app X) ≫ (ihom B').map ((ihom A').map x.hom) =
      (pre (a.inv ⊗ₘ b.inv)).app X ≫ (ihom (A' ⊗ B')).map x.hom ≫
        (ihomCurryIso A' B' X').hom := by
  rw [ihomCurryIso_hom, ihomCurryIso_hom,
    ← ihomCurry_naturality_second_assoc A b.inv X, ← ihomCurry_naturality_first_assoc a.inv B' X]
  have hp : (pre (A ◁ b.inv)).app X ≫ (pre (a.inv ▷ B')).app X =
      (pre (a.inv ⊗ₘ b.inv)).app X := by
    rw [tensorHom_def, pre_map, NatTrans.comp_app]
  slice_lhs 1 2 => exact hp
  rw [Category.assoc, ← ihomCurry_naturality]

end CategoryTheory.MonoidalClosedComparison
