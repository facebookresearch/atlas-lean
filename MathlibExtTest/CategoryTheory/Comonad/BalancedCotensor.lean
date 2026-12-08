/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/
module

public import MathlibExt.CategoryTheory.Comonad.BalancedCotensor

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

namespace CategoryTheory.Comonad

universe v₁ v₂ v₃ u₁ u₂ u₃

variable {C : Type u₁} [Category.{v₁} C]
variable {D : Type u₂} [Category.{v₂} D]
variable {A : Type u₃} [Category.{v₃} A]
variable {G : Comonad C}
variable [HasEqualizers (A ⥤ D)]
variable {R R' R'' : RightComodule G D}
variable {L L' L'' : LeftComodule A G}

example : balancedCotensorι G R L ≫ cobalanceFst G R L =
    balancedCotensorι G R L ≫ cobalanceSnd G R L :=
  balancedCotensor_condition

example {Q : A ⥤ D} (k : Q ⟶ cobarObj G R L 0)
    (h : k ≫ cobalanceFst G R L = k ≫ cobalanceSnd G R L) :
    balancedCotensorLift k h ≫ balancedCotensorι G R L = k :=
  balancedCotensorLift_ι k h

example (fR : R ⟶ R') (fL : L ⟶ L') :
    balancedCotensorMap fR fL ≫ balancedCotensorι G R' L' =
      balancedCotensorι G R L ≫ cobarMap fR fL 0 :=
  balancedCotensorMap_ι fR fL

example (fR : R ⟶ R') (gR : R' ⟶ R'')
    (fL : L ⟶ L') (gL : L' ⟶ L'') :
    balancedCotensorMap fR fL ≫ balancedCotensorMap gR gL =
      balancedCotensorMap (fR ≫ gR) (fL ≫ gL) :=
  balancedCotensorMap_comp fR gR fL gL

example : RightComodule G D × LeftComodule A G ⥤ A ⥤ D :=
  balancedCotensorFunctor G

example : RightComodule G D × LeftComodule A G ⥤
    CosimplicialObject.Augmented (A ⥤ D) :=
  balancedCotensorCoaugmentedFunctor G

#print axioms balancedCotensor_condition
#print axioms balancedCotensor_hom_ext
#print axioms balancedCotensorMap_comp
#print axioms balancedCotensorCoaugmentedMap_comp

end CategoryTheory.Comonad
