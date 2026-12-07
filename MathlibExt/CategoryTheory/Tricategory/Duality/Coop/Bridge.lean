/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author : @toskua, Avocado
-/
import MathlibExt.CategoryTheory.Tricategory.Duality.Coop.Naturality
import MathlibExt.CategoryTheory.Tricategory.Duality.Coop.BridgePrerequisites
import MathlibExt.CategoryTheory.Tricategory.Duality.Coop.SquareTensor
import MathlibExt.CategoryTheory.Bicategory.Duality.Coop.Coherence
import MathlibExt.CategoryTheory.Tricategory.Basic

set_option linter.style.setOption false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedVariables false

/-!
# `T^{coop}` left-unitor source-naturality bridge

Identifies the source-naturality 2-cell `TricategoryData.lUnitSrcNat` in the
coopposite tricategory with the `B`-side isomorphism `lUnitSrcNatIso`, via the
`squareTensorRight` Coop bridge and the `lUnitNat` Coop identification.
-/

namespace CategoryTheory
namespace TriDual
namespace Coop

open CategoryTheory.TricategoryStruct
open CategoryTheory.TricategoryData
open CategoryTheory.TriDual
open Bicategory

universe x w v u

variable {B : Type u} [TricategoryData.{x, w, v, u} B]
variable {a b c : B} {f0 f1 : a ⟶ b} {g0 g1 : b ⟶ c}

set_option maxHeartbeats 1000000 in
-- Coop left-unitor bridge needs heavy synthesis
set_option synthInstance.maxHeartbeats 100000 in
-- Coop bridge synthesis
theorem lUnitSrcNat_coop_hom (u1 : f1 ⟶ f0) (u2 : g1 ⟶ g0) :
    HEq
      (@TricategoryData.lUnitSrcNat (TriDual.Coop B) TriDual.Coop.tricategoryData
        (a := TriDual.Coop.of (B:=B) a) (b := TriDual.Coop.of (B:=B) b)
        (c := TriDual.Coop.of (B:=B) c) (f := f0) (f' := f1) (g := g0) (g' := g1) u1 u2)
      (lUnitSrcNatIso (B := B) (a := a) (b := b) (c := c) (f0 := f0)
        (f1 := f1) (g0 := g0) (g1 := g1) u1 u2).hom := by
  unfold TricategoryData.lUnitSrcNat lUnitSrcNatIso
  have hCoop : HEq
      (TricategoryStruct.squareTensorRight (B := TriDual.Coop B)
        (a := TriDual.Coop.of (B:=B) a) (b := TriDual.Coop.of (B:=B) b)
        (c := TriDual.Coop.of (B:=B) c)
        (TricategoryData.lUnitNat (B := TriDual.Coop B)
          (a := TriDual.Coop.of (B:=B) a) (b := TriDual.Coop.of (B:=B) b)
          (f := f0) (f' := f1) u1) u2).hom
      (TricategoryStruct.squareTensorRight (B := B)
        (_root_.CategoryTheory.Coop.homIso
          (X := ((a : B) ⟶ b))
          (TricategoryData.lUnitNat (B := TriDual.Coop B)
            (a := TriDual.Coop.of (B:=B) a) (b := TriDual.Coop.of (B:=B) b)
            (f := f0) (f' := f1) u1)) u2).hom :=
    squareTensorRight_coop_hom
      (B := B)
      (s := (_root_.CategoryTheory.Coop.homIso
        (X := ((a : B) ⟶ b))
        (TricategoryData.lUnitNat (B := TriDual.Coop B)
          (a := TriDual.Coop.of (B:=B) a) (b := TriDual.Coop.of (B:=B) b)
          (f := f0) (f' := f1) u1)).symm)
      (w := u2)
  have hB : HEq
      (TricategoryStruct.squareTensorRight (B := B)
        (_root_.CategoryTheory.Coop.homIso
          (X := ((a : B) ⟶ b))
          (TricategoryData.lUnitNat (B := TriDual.Coop B)
            (a := TriDual.Coop.of (B:=B) a) (b := TriDual.Coop.of (B:=B) b)
            (f := f0) (f' := f1) u1)) u2).hom
      (TricategoryStruct.squareTensorRight (B := B)
        (lUnitInvNaturalityIso (B := B) (a := a) (b := b) (f0 := f0) (f1 := f1) u1) u2).hom :=
    squareTensorRight_lUnitNat_coop_heq (B := B) u1 u2
  exact hCoop.trans hB

end Coop
end TriDual
end CategoryTheory
