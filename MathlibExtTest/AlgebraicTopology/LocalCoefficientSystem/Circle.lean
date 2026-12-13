/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicTopology.LocalCoefficientSystem.Circle.Subdivision
import MathlibExt.AlgebraicTopology.LocalCoefficientSystem.Circle.Sign
import Mathlib.Tactic

/-!
# Lift, subdivision and transfer checks for nonconstant and constant circle coefficients
-/

noncomputable section
open CategoryTheory CategoryTheory.Limits HomologicalComplex CellularTopology.CircleMonodromy
namespace CircleMonodromyTest
local notation "negLine" => CellularTopology.CircleMonodromy.flip
private abbrev down : (ComplexShape.down ℕ).Rel 1 0 := rfl
private abbrev up : (ComplexShape.up ℕ).Rel 0 1 := rfl
private def shear : (ℤ × ℤ) ≃ₗ[ℤ] (ℤ × ℤ) where
  toFun x := (x.1 + x.2, x.2)
  invFun x := (x.1 - x.2, x.2)
  left_inv x := by simp
  right_inv x := by simp
  map_add' x y := by ext <;> simp; ring
  map_smul' t x := by ext <;> simp [mul_add]

example : boundary (segment (-3) (7 : ℤ)) = Finsupp.single (-3) 7 - Finsupp.single 0 7 :=
  boundary_segment ..
example (x : ℤ →₀ ℤ) : contract (boundary x) = x := contract_boundary x
example : balancedEquiv shear (mark shear (-1) (4, 3)) = (1, 3) := by rw [balanced_read]; decide
example : normMap shear 3 (2, 1) = (9, 3) := by rw [norm_apply]; decide
example : evalAtZero shear (boundary (segment 3 (2, 1))) = (3, 0) :=
  (block_read shear 3 (2, 1)).2.trans (by decide)
example : let v := (cochainEquiv shear).symm (2, 1)
          v.val (-1) - v.val 0 = (1, 0) := by
  dsimp only
  rw [backward_coboundary, AddEquiv.apply_symm_apply]; decide
example : foldVertices (A := ℤ × ℤ) 2 (lifted shear 2 (2, 1)) = (9, 3) := by
  rw [fold_lifted, norm_apply]; decide
example : returnMap shear 2 (expand shear 2 (2, 1)) = (9, 3) := by
  rw [return_expand, norm_apply]; decide
example : returnMap shear 2 (vertex (A := ℤ × ℤ) 2 (2, 1)) = (2, 1) := return_vertex ..
example : allLifts shear 2 down (by decide) ≫ collapseTree shear 2 down (by decide) =
    sheets shear down (by decide) 3 := allLifts_collapse ..
example : expandTree shear 2 up (by decide) ≫ descendSheets shear 2 up (by decide) =
    longEdge shear up (by decide) 3 := expand_descend ..
example : Nonempty ((chains negLine).homology 0 ≃ₗ[ℤ] ZMod 2) := sign_groups.1
example : IsZero ((cellularCochains negLine).homology 0) := sign_groups.2.2.1
example : IsZero ((chains negLine).homology 4) := (sign_groups.2.2.2.2 2).1
example : parity up (by decide) (fibreClass negLine up (by decide) 5) = 1 :=
  (parity_class up (by decide) 5).trans (by decide)
example : parity down (by decide) (homologyMap (longEdge negLine down (by decide) 4) 0
    (fibreClass (negLine ^ 4) down (by decide) 3)) = 1 :=
  (sign_cover down (by decide) 2 3).1.trans (by decide)
example : homologyMap (sheets negLine up (by decide) 4) 1
    (fibreClass negLine up (by decide) 1) = 0 :=
  (sign_cover up (by decide) 2 1).2.1
example : homologyMap (sheets negLine up (by decide) 5) 1 (fibreClass negLine up (by decide) 1) =
    fibreClass (negLine ^ 5) up (by decide) 1 := (sign_cover up (by decide) 2 1).2.2
example : normMap (LinearEquiv.refl ℤ ℤ) 4 3 = 12 := by rw [norm_apply]; decide

end CircleMonodromyTest
