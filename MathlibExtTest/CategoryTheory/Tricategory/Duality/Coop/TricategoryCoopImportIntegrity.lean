/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExt.CategoryTheory.Tricategory.Duality.Coop.Bridge

/-!
# Import checks for tricategorical `Coop`

The object and 1-cell boundaries stay in place, and the `Coop` 2-cell
boundaries reverse. The transported left-unitor source and target use the
original inverses at a data parent, without a tricategory axiom.
-/

namespace CategoryTheory.TriDual.CoopImportIntegrity

open CategoryTheory.TricategoryStruct CategoryTheory.TricategoryData
open CategoryTheory.TriDual.Coop

universe x w v u

section Struct

variable {B : Type u} [TricategoryStruct.{x, w, v, u} B] {a b : B}

example : TricategoryStruct.{x, w, v, u} (TriDual.Coop B) :=
  TriDual.Coop.tricategoryStruct

example : (of a ⟶ of b) = (a ⟶ b) := rfl

example (f g : a ⟶ b) :
    @Quiver.Hom ((a : B) ⟶ b)
      (@_root_.CategoryTheory.Coop.categoryStruct ((a : B) ⟶ b) _).toQuiver f g =
    (g ⟶ f) := rfl

example {f g : a ⟶ b} (η θ : g ⟶ f) :
    @Quiver.Hom _
      (@_root_.CategoryTheory.Coop.homCategory ((a : B) ⟶ b) _ f g).toCategoryStruct.toQuiver η θ =
    (θ ⟶ η) := rfl

end Struct

section Data

variable {B : Type u} [TricategoryData.{x, w, v, u} B] {a b c : B}
variable {f0 f1 : a ⟶ b} {g0 g1 : b ⟶ c}

noncomputable example : TricategoryData.{x, w, v, u} (TriDual.Coop B) :=
  TriDual.Coop.tricategoryData

example (u1 : f1 ⟶ f0) (u2 : g1 ⟶ g0) :
    HEq
      (@TricategoryData.lUnitSrcNat (TriDual.Coop B) TriDual.Coop.tricategoryData
        (a := of a) (b := of b) (c := of c) (f := f0) (f' := f1) (g := g0) (g' := g1) u1 u2)
      (lUnitSrcNatIso (B := B) (a := a) (b := b) (c := c) (f0 := f0)
        (f1 := f1) (g0 := g0) (g1 := g1) u1 u2).hom :=
  lUnitSrcNat_coop_hom u1 u2

example (u1 : f1 ⟶ f0) (u2 : g1 ⟶ g0) :
    HEq
      (@TricategoryData.lUnitTgtNat (TriDual.Coop B) TriDual.Coop.tricategoryData
        (a := of a) (b := of b) (c := of c) (f := f0) (f' := f1) (g := g0) (g' := g1) u1 u2)
      (lUnitTgtNatIso (B := B) u1 u2).hom :=
  lUnitTgtNat_coop_hom u1 u2

end Data

end CategoryTheory.TriDual.CoopImportIntegrity
