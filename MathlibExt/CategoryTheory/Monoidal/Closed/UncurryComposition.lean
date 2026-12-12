/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua

import Mathlib.CategoryTheory.Monoidal.Closed.Basic
import Mathlib.CategoryTheory.Monoidal.Braided.Basic

set_option autoImplicit false
noncomputable section

namespace CategoryTheory.MonoidalClosed

open CategoryTheory MonoidalCategory
universe uC vC
variable {C : Type uC} [Category.{vC} C] [MonoidalCategory C] [SymmetricCategory C]
  [MonoidalClosed C]

/-- Every original closed coefficient composite retains the source braid and whole uncurry. -/
theorem braiding_uncurry_comp {A X Y H : C}
    (g : A ⟶ H) (f : H ⟶ (ihom X).obj Y) :
    (β_ A X).hom ≫ MonoidalClosed.uncurry (g ≫ f) =
      (β_ X A).inv ≫ (X ◁ g) ≫ MonoidalClosed.uncurry f := by
  rw [SymmetricCategory.braiding_swap_eq_inv_braiding X A, MonoidalClosed.uncurry_natural_left]

end CategoryTheory.MonoidalClosed
