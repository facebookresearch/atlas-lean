/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author : @toskua, Avocado
-/
import MathlibExt.CategoryTheory.Tricategory.Adjunction.Mate

/-!
# Mate identities tests

Representative pins for the neutral tricategory mate theorems: the associator
case and one unitor case applied to generic cells. The remaining
`mateEquiv_*` theorems are proved in production
(`MathlibExt/CategoryTheory/Tricategory/Adjunction/Mate.lean`) and counted as
implicit tests. No terminal-only tests.
-/

namespace CategoryTheory.Tricategory.Adjunction.MateTests

open CategoryTheory CategoryTheory.Bicategory CategoryTheory.TricategoryData
open TricategoryStruct CategoryTheory.Pseudofunctor
open scoped CategoryTheory.Pseudofunctor.StrongTrans

universe x w v u

variable {B : Type u} [TricategoryCells.{x, w, v, u} B]
variable {a b c d : B}
variable {f f' : a ⟶ b} {g g' : b ⟶ c} {h h' : c ⟶ d}
variable (u₁ : f ⟶ f') (u₂ : g ⟶ g') (u₃ : h ⟶ h')

/-- `α•` naturality is the inverse mate of `α` naturality. -/
example :
    Bicategory.mateEquiv (adjAssoc f g h) (adjAssoc f' g' h') (assocNat u₁ u₂ u₃).hom
      = ((associator (B := B) (a := a) (b := b) (c := c) (d := d)).inv.naturality
          (a := (f, g, h)) (b := (f', g', h')) (u₁, u₂, u₃)).inv :=
  mateEquiv_assocNat u₁ u₂ u₃

/-- `λ•` naturality is the inverse mate of `λ` naturality. -/
example :
    Bicategory.mateEquiv (adjLUnit f) (adjLUnit f') (lUnitNat u₁).hom
      = (TricategoryData.leftUnitor.inv.naturality u₁).inv :=
  mateEquiv_lUnitNat u₁


end CategoryTheory.Tricategory.Adjunction.MateTests
