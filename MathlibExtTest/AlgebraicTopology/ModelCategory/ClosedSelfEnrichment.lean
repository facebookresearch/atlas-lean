/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicTopology.ModelCategory.ClosedSelfEnrichment

/-! Clients of the actual tensor and cotensor adjunctions and model-category corner. -/

open CategoryTheory HomotopicalAlgebra MonoidalCategory MonoidalClosed
open scoped MonoidalClosed

universe u v

noncomputable section

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [MonoidalClosed C]

example (X : C) : tensorLeft X ⊣ eCoyoneda C X := ClosedSelfEnrichment.tensorAdjunction X

example [SymmetricCategory C] (Y : C) :
    (internalHom.flip.obj Y).rightOp ⊣ (eHomFunctor C C).flip.obj Y :=
  ClosedSelfEnrichment.cotensorAdjunction Y

example [SymmetricCategory C] (A M Y : C) (g : A ⟶ (ihom M).obj Y) :
    ClosedSelfEnrichment.homSwap A M Y g = curry ((β_ A M).hom ≫ uncurry g) := rfl

example [SymmetricCategory C] (A M Y : C) (g : A ⟶ (ihom M).obj Y) :
    (ClosedSelfEnrichment.homSwap A M Y).symm
        (curry ((β_ A M).hom ≫ uncurry g)) = g :=
  (ClosedSelfEnrichment.homSwap A M Y).left_inv g

example [BraidedCategory C] [ModelCategory C] (hPP : MonoidalPushoutProductAxiom C)
    (X : C) [IsCofibrant X] {M M' : C} (i : M ⟶ M') (hi : cofibrations C i) :
    cofibrations C ((tensorLeft X).map i) :=
  ClosedSelfEnrichment.tensor_cofibration hPP X i hi

example [ModelCategory C] (hPP : MonoidalPushoutProductAxiom C)
    {M M' : C} (i : M ⟶ M') (hi : cofibrations C i) (Y : C) [IsFibrant Y] :
    fibrations C ((pre i).app Y) :=
  ClosedSelfEnrichment.pre_fibration hPP i hi Y

end
