/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author : @toskua, Avocado
-/
import MathlibExt.CategoryTheory.Tricategory.Duality.Coop.BridgePrerequisites
import Mathlib.CategoryTheory.Bicategory.FunctorBicategory.Pseudo

namespace CategoryTheory.TriDual.Coop.BridgePrerequisitesTests

open CategoryTheory
open CategoryTheory.TriDual.Coop
open scoped Pseudofunctor.StrongTrans

universe x w v u

variable {B : Type u} [TricategoryData.{x, w, v, u} B]
variable {a b : B} {f0 f1 : a ⟶ b}
variable (u1 : f1 ⟶ f0)

-- Hom bridge: direct reuse of integrated `lUnitNat_coop_hom`
example : HEq
    (_root_.CategoryTheory.Coop.homIso (X := ((a : B) ⟶ b))
      (@TricategoryData.lUnitNat (Coop B) Coop.tricategoryData
        (a := of a) (b := of b) (f := f0) (f' := f1) u1)).hom
    (((TricategoryData.leftUnitor (B := B) (a := a) (b := b)).inv).naturality u1).hom :=
  lUnitNat_coop_hom (B := B) u1

-- Inv bridge: `lUnitNat_coop_inv` mirrors the same transport for `.inv`
example : HEq
    (_root_.CategoryTheory.Coop.homIso (X := ((a : B) ⟶ b))
      (@TricategoryData.lUnitNat (Coop B) Coop.tricategoryData
        (a := of a) (b := of b) (f := f0) (f' := f1) u1)).inv
    (((TricategoryData.leftUnitor (B := B) (a := a) (b := b)).inv).naturality u1).inv :=
  lUnitNat_coop_inv (B := B) u1

-- Lift through squareTensorRight: direct specialization via
-- structurally explicit helper + `lUnitNat_coop_hom`
example {c : B} {g0 g1 : b ⟶ c} (u2 : g1 ⟶ g0) : HEq
    (TricategoryStruct.squareTensorRight (B := B)
      (_root_.CategoryTheory.Coop.homIso (X := ((a : B) ⟶ b))
        (@TricategoryData.lUnitNat (Coop B) Coop.tricategoryData
          (a := of a) (b := of b) (f := f0) (f' := f1) u1)) u2).hom
    (TricategoryStruct.squareTensorRight (B := B)
      (lUnitInvNaturalityIso (B := B) (a := a) (b := b) (f0 := f0) (f1 := f1) u1) u2).hom :=
  squareTensorRight_lUnitNat_coop_heq (B := B) u1 u2

end CategoryTheory.TriDual.Coop.BridgePrerequisitesTests
