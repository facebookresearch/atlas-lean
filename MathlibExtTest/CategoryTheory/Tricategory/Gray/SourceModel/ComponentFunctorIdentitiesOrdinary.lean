/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExt.CategoryTheory.Tricategory.Gray.SourceModel.ComponentFunctorIdentities

/-!
# Whole native pseudofunctor identity clients

The comparisons are equalities of complete pseudofunctors, not just their object
maps. The native component Gray dictionary is supplied explicitly in each type.
-/

namespace CategoryTheory.GrayCategory.ComponentFunctorIdentitiesTests

open TricategoryStruct

universe x w v u

attribute [local instance] GrayCategoryStruct.homBicategory
attribute [local instance] GrayCategoryStruct.homStrict

variable {T : Type u} [GrayCategory.{x, w, v} T]

example (a b c d : T) :
    letI : TricategoryStruct.{x, w, v, u} T := toTricategoryStruct T
    TricategoryStruct.compL a b c d = TricategoryStruct.compR a b c d :=
  native_compL_eq_compR a b c d

example (a b : T) :
    letI : TricategoryStruct.{x, w, v, u} T := toTricategoryStruct T
    TricategoryStruct.unitL a b = Pseudofunctor.id (a ⟶ b) :=
  native_unitL_eq_id a b

example (a b : T) :
    letI : TricategoryStruct.{x, w, v, u} T := toTricategoryStruct T
    TricategoryStruct.unitR a b = Pseudofunctor.id (a ⟶ b) :=
  native_unitR_eq_id a b

#print axioms CategoryTheory.GrayCategory.native_compL_eq_compR
#print axioms CategoryTheory.GrayCategory.native_unitL_eq_id
#print axioms CategoryTheory.GrayCategory.native_unitR_eq_id

end CategoryTheory.GrayCategory.ComponentFunctorIdentitiesTests
