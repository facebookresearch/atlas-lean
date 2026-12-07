/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Representative nontrivial `Coop` naturality bridges: this file checks a small
sample of `HEq` bridges from `Coop` naturality 3-cells to B-side pastings,
not every helper.
Author : @toskua, Avocado
-/
import MathlibExt.CategoryTheory.Tricategory.Duality.Coop.NaturalityBridges

namespace CategoryTheory.TriDual.Coop.NaturalityTests

open CategoryTheory
open CategoryTheory.TricategoryStruct
open CategoryTheory.TricategoryData
open CategoryTheory.TriDual.Coop

universe x w v u

variable {B : Type u} [TricategoryData.{x, w, v, u} B]
variable {a b c d e : B}
variable {f0 f1 : a ⟶ b} {g0 g1 : b ⟶ c} {h0 h1 : c ⟶ d} {i0 i1 : d ⟶ e}
variable (u1 : f1 ⟶ f0) (u2 : g1 ⟶ g0) (u3 : h1 ⟶ h0) (u4 : i1 ⟶ i0)

-- Explicit bridge application: the `Coop` pentagonator target naturality 3-cell
-- is `HEq` to the `.hom` of the B-side inverse pasting.

example :
    HEq
      (@TricategoryData.pentTgtNat (TriDual.Coop B) TriDual.Coop.tricategoryData
        (a := of a) (b := of b) (c := of c) (d := of d) (e := of e)
        (f := f0) (f' := f1) (g := g0) (g' := g1)
        (h := h0) (h' := h1) (i := i0) (i' := i1) u1 u2 u3 u4)
      (pentTgtNatIso (B := B) u1 u2 u3 u4).hom :=
  pentTgtNat_coop_hom u1 u2 u3 u4

-- Explicit bridge application: the `Coop` left unitor target naturality 3-cell
-- is `HEq` to the `.hom` of the B-side inverse pasting.

example {a b c : B} {f0 f1 : a ⟶ b} {g0 g1 : b ⟶ c} (u1 : f1 ⟶ f0) (u2 : g1 ⟶ g0) :
    HEq
      (@TricategoryData.lUnitTgtNat (TriDual.Coop B) TriDual.Coop.tricategoryData
        (a := of a) (b := of b) (c := of c)
        (f := f0) (f' := f1) (g := g0) (g' := g1) u1 u2)
      (lUnitTgtNatIso (B := B) u1 u2).hom :=
  lUnitTgtNat_coop_hom u1 u2

example {a b : B} {f0 f1 : a ⟶ b} (u : f1 ⟶ f0) :=
  lUnitNat_coop_hom (B := B) (a := a) (b := b) (f0 := f0) (f1 := f1) u

end CategoryTheory.TriDual.Coop.NaturalityTests
