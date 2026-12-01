/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Monoidal.Cartesian.AdjunctionHomMul

/-! Tests for `MathlibExt.CategoryTheory.Monoidal.Cartesian.AdjunctionHomMul`. -/

open CategoryTheory Limits MonObj

attribute [local instance] Functor.monObjObj

namespace AdjunctionHomMulTest

#check @Adjunction.homEquiv_mul
#check @Adjunction.homEquiv_symm_mul
#check @Over.mapPullbackAdj_homEquiv_symm_apply_left

variable {C D : Type*} [Category C] [Category D] [CartesianMonoidalCategory C]
  [CartesianMonoidalCategory D] {L : C ⥤ D} {R : D ⥤ C} [R.Monoidal] (adj : L ⊣ R)

/-- The transpose of a square is the square of the transpose. -/
example {X : C} {M : D} [MonObj M] (a : L.obj X ⟶ M) :
    adj.homEquiv X M (a * a) = adj.homEquiv X M a * adj.homEquiv X M a :=
  adj.homEquiv_mul a a

/-- The inverse transpose of a square is the square of the inverse transpose. -/
example {X : C} {M : D} [MonObj M] (a : X ⟶ R.obj M) :
    (adj.homEquiv X M).symm (a * a) = (adj.homEquiv X M).symm a * (adj.homEquiv X M).symm a :=
  adj.homEquiv_symm_mul a a

end AdjunctionHomMulTest
