/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author : @toskua, Avocado
-/
module

import MathlibExt.CategoryTheory.Tricategory.Morphism.Trihomomorphism.Cells
import MathlibExtTest.CategoryTheory.Tricategory.Fixtures

/-!
# TrihomCells focused tests

Focused compile-time checks for `TrihomCells` over the shared terminal fixture:
a test-local honest extension `C0` of `TrihomData.id`, one chi-square whiskering
helper boundary, `mapSquare`, the delta inverse-right-unitor orientation pin,
and the three `omega`/`gamma`/`delta` naturality field equations.
Basic `TricategoryStruct`/`Data`/`Cells` coverage lives in `BasicTests`.
-/
namespace CategoryTheory.Tricategory.TrihomCellsTests

open CategoryTheory CategoryTheory.Bicategory CategoryTheory.Pseudofunctor
open CategoryTheory.Pseudofunctor.StrongTrans
open CategoryTheory.Tricategory
open TricategoryStruct TricategoryData TricategoryCells TrihomData TrihomCells
open CategoryTheory.Tricategory.Fixtures

abbrev F0 : TrihomData.{0,0,0,0,0,0,0,0} T0 T0 := TrihomData.id.{0,0,0,0} T0

/-! ## Honest explicit TrihomCells extending TrihomData.id -/

def C0 : TrihomCells.{0,0,0,0,0,0,0,0} T0 T0 where
  toTrihomData := F0
  omega f g h := Iso.refl _
  omega_naturality u1 u2 u3 := by
    -- terminal T0 has unique 3-cells, both sides definitionally PUnit.unit
    rfl
  gamma f := Iso.refl _
  gamma_naturality u := by rfl
  delta f := Iso.refl _
  delta_naturality u := by rfl

-- Extension pin: the test-local cells structure sits over `TrihomData.id`.
example : C0.toTrihomData = F0 := rfl

-- Representative chi-square whiskering helper boundary.
example {a b c : T0} (f : a ⟶ b) {g g' : b ⟶ c} (θ : g ⟶ g') :
    (C0.map₁ f ◁ₜ C0.map₂ θ) ≫ C0.chiApp f g' ≅
      C0.chiApp f g ≫ C0.map₂ (f ◁ₜ θ) :=
  C0.chiNatWhiskerLeft f θ

-- `mapSquare` unfolds to the hom-pseudofunctor transport.
example {a b : T0} {x y z w : a ⟶ b} {p : x ⟶ y} {q : y ⟶ w} {p' : x ⟶ z} {q' : z ⟶ w}
    (s : p ≫ q ≅ p' ≫ q') :
    C0.mapSquare s =
      ((C0.homPf a b).mapComp p q).symm ≪≫ (C0.homPf a b).map₂Iso s ≪≫
        (C0.homPf a b).mapComp p' q' := rfl

-- Delta orientation pinned to inverse right unitor, not `rUnit₂`.
example {a b : T0} (f : a ⟶ b) :
    C0.toTrihomData.deltaSrc f = C0.map₂ (rUnit₂Inv f) := rfl

-- The three naturality field equations hold on the test-local construction.
example {a b c d : T0} {f f' : a ⟶ b} {g g' : b ⟶ c} {h h' : c ⟶ d}
    (u1 : f ⟶ f') (u2 : g ⟶ g') (u3 : h ⟶ h') :
    ((C0.map₂ u1 ⊗ₜ C0.map₂ u2) ⊗ₜ C0.map₂ u3) ◁ (C0.omega f' g' h').hom ≫
        C0.omegaTgtNat u1 u2 u3 =
      C0.omegaSrcNat u1 u2 u3 ≫ (C0.omega f g h).hom ▷ C0.map₂ (u1 ⊗ₜ (u2 ⊗ₜ u3)) :=
  C0.omega_naturality u1 u2 u3

example {a b : T0} {f f' : a ⟶ b} (u : f ⟶ f') :
    (𝟙 (C0.obj a) ◁ₜ C0.map₂ u) ◁ (C0.gamma f').hom ≫ C0.gammaTgtNat u =
      C0.gammaSrcNat u ≫ (C0.gamma f).hom ▷ C0.map₂ u :=
  C0.gamma_naturality u

example {a b : T0} {f f' : a ⟶ b} (u : f ⟶ f') :
    C0.map₂ u ◁ (C0.delta f').hom ≫ C0.deltaTgtNat u =
      C0.deltaSrcNat u ≫ (C0.delta f).hom ▷ C0.map₂ (u ▷ₜ 𝟙 b) :=
  C0.delta_naturality u

end CategoryTheory.Tricategory.TrihomCellsTests
