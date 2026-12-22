/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
import Mathlib.CategoryTheory.Monoidal.Closed.Basic

/-!
# Complete evaluation naturality from the whole represented-Hom comparison

An actual whole comparison square for the original source and target maps
implies the complete evaluation square. Every source, target, represented
object and supplied arrow remains; no universal-property outcome is used.
-/

noncomputable section
universe u v
open CategoryTheory Category MonoidalCategory MonoidalClosed
open scoped MonoidalCategory

namespace CategoryTheory.MonoidalClosed
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [MonoidalClosed C]

/-- The whole original source/target Hom comparison proves the actual complete evaluation square. -/
@[reassoc] theorem evaluation_natural_of_comparison (A A' B B' H H' : C)
    (e : H ⟶ (ihom A).obj B) (e' : H' ⟶ (ihom A').obj B')
    (m : H ⟶ H') (a : A' ⟶ A) (b : B ⟶ B')
    (h : m ≫ e' = e ≫ (pre a).app B ≫ (ihom A').map b) :
    A' ◁ m ≫ (A' ◁ e' ≫ (ihom.ev A').app B') =
      a ▷ H ≫ (A ◁ e ≫ (ihom.ev A).app B) ≫ b := by
  rw [← whiskerLeft_comp_assoc, h]
  simp only [whiskerLeft_comp, Category.assoc]
  rw [ihom.ev_naturality, id_tensor_pre_app_comp_ev_assoc, whisker_exchange_assoc]

end CategoryTheory.MonoidalClosed
