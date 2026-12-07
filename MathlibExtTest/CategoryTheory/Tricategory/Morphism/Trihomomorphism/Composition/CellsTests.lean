/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/


/-
Author : @toskua, Avocado
-/

import MathlibExt.CategoryTheory.Tricategory.Morphism.Trihomomorphism.Composition.Cells
import MathlibExt.CategoryTheory.Tricategory.Morphism.Trihomomorphism.Composition.GammaNaturality
import MathlibExtTest.CategoryTheory.Tricategory.Fixtures

/-!
# Trihomomorphism composition cells tests

Generic compile-time consumers pinning the composite `γ`/`δ` endpoint types,
the `γ` naturality square for arbitrary tricategories, and the composite
`mapComp₃` factorization over the shared terminal fixture.
-/

namespace CategoryTheory.Tricategory.TrihomCells.CompTests

open CategoryTheory CategoryTheory.Bicategory CategoryTheory.Pseudofunctor
open CategoryTheory.Tricategory
open TricategoryStruct TricategoryData
open CategoryTheory.Tricategory.Fixtures

open scoped Pseudofunctor.StrongTrans

universe x₁ w₁ v₁ u₁ x₂ w₂ v₂ u₂ x₃ w₃ v₃ u₃

variable {S : Type u₁} [TricategoryData.{x₁, w₁, v₁, u₁} S]
variable {T : Type u₂} [TricategoryData.{x₂, w₂, v₂, u₂} T]
variable {U : Type u₃} [TricategoryData.{x₃, w₃, v₃, u₃} U]
variable (F : TrihomCells S T) (G : TrihomCells T U)
variable {a b : S} (f : a ⟶ b)

/-! ## Composite γ naturality -/

example {f f' : a ⟶ b} (u : f ⟶ f') :
    let K := TrihomData.comp F.toTrihomData G.toTrihomData
    (𝟙 (K.obj a) ◁ₜ K.map₂ u) ◁ (compGamma F G f').hom ≫ K.gammaTgtNat u =
      K.gammaSrcNat u ≫ (compGamma F G f).hom ▷ K.map₂ u :=
  compGamma_naturality F G u

/-! ## Composite δ endpoints -/

example : (TrihomData.comp F.toTrihomData G.toTrihomData).deltaSrc f ≅
    (TrihomData.comp F.toTrihomData G.toTrihomData).deltaTgt f :=
  compDelta F G f

/-! ## Composite mapComp₃ factorization (terminal fixture) -/

abbrev F0 : TrihomData.{0,0,0,0,0,0,0,0} T0 T0 := TrihomData.id.{0,0,0,0} T0

-- Cancellation corollary: composing the factored composite `mapComp₃` with the
-- inverse of its `G`-factor recovers `G.map₃Iso` of `F.mapComp₃`. This uses
-- `comp_mapComp₃_factor` essentially; the goal is a distinct equation, not a
-- restatement of its right-hand side.
example {a b : T0} {x y z w : a ⟶ b} (p : x ⟶ y) (q : y ⟶ z) (r : z ⟶ w) :
    (TrihomData.comp F0 F0).mapComp₃ p q r ≪≫
      (F0.mapComp₃ (F0.map₂ p) (F0.map₂ q) (F0.map₂ r)).symm =
      F0.map₃Iso (F0.mapComp₃ p q r) := by
  rw [TrihomData.comp_mapComp₃_factor]
  apply Iso.ext
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.hom_inv_id,
    Category.comp_id]

/-! ## Composite mapId₂ factorization -/

example {a b : S} (f : a ⟶ b) :
    (TrihomData.comp F.toTrihomData G.toTrihomData).mapId₂ f =
      G.toTrihomData.map₃Iso (F.toTrihomData.mapId₂ f) ≪≫
        G.toTrihomData.mapId₂ (F.toTrihomData.map₁ f) :=
  TrihomData.comp_mapId₂_factor F.toTrihomData G.toTrihomData f

end CategoryTheory.Tricategory.TrihomCells.CompTests
