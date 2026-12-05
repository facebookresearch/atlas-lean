/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.CategoryTheory.SmallObject.CellularNormalization.Coproducts

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.SmallObject.CellularNormalization
open CategoryTheory.MorphismProperty.CoproductCells

universe u v w κ

variable {C : Type u} [Category.{v} C]
variable {I : Type w} [LinearOrder I] [WellFoundedLT I]
  [HasColimitsOfShape (Discrete I) C]
  {A B : I → C} (f : ∀ i, A i ⟶ B i)
  (K : I → OriginalInnerShape.{κ})
  (c : ∀ i, TransfiniteCompositionOfShape (K i).carrier (f i))
  [∀ i, HasPushoutsAlong (cellSourceInjection f i)]

example (i : I) (k : (K i).carrier) :
    (coordinateInnerHistory f K c i).F.obj k =
      pushout ((c i).isoBot.inv ≫ (c i).F.map (homOfLE (bot_le : ⊥ ≤ k)))
        (cellSourceInjection f i) := coordinateInnerHistory_stage f K c i k

example (i : I) :
    let _ : SuccOrder (cellOrder I) := SuccOrder.ofLinearWellFoundedLT _
    f i ≫ cellTargetInjection f i = cellSourceInjection f i ≫
      (coordinatePresentation f).F.map (homOfLE (Order.le_succ (cellIndex i))) := by
  let _ : SuccOrder (cellOrder I) := SuccOrder.ofLinearWellFoundedLT _
  exact cell_injection_comm f i
