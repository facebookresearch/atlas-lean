/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/


/-
Author: @toskua
-/

import MathlibExt.CategoryTheory.Tricategory.Morphism.Trihomomorphism.Composition.CompCells

/-!
# Composite `TrihomCells` clients

Compile-time clients pinning the assembled data, comparison cells, and all three
naturality fields of `TrihomCells.comp`.
-/

namespace CategoryTheory.Tricategory.TrihomCells.CompCellsTests

open CategoryTheory CategoryTheory.Bicategory CategoryTheory.Pseudofunctor
open CategoryTheory.Tricategory
open TricategoryStruct TricategoryData TricategoryCells TrihomData

open scoped Pseudofunctor.StrongTrans

universe x₁ w₁ v₁ u₁ x₂ w₂ v₂ u₂ x₃ w₃ v₃ u₃

variable {S : Type u₁} [TricategoryData.{x₁, w₁, v₁, u₁} S]
variable {T : Type u₂} [TricategoryData.{x₂, w₂, v₂, u₂} T]
variable {U : Type u₃} [TricategoryData.{x₃, w₃, v₃, u₃} U]
variable (F : TrihomCells S T) (G : TrihomCells T U)

/-! ## Data and comparison projections -/

example : (TrihomCells.comp F G).toTrihomData =
    TrihomData.comp F.toTrihomData G.toTrihomData :=
  TrihomCells.comp_toTrihomData F G

example {a b : S} (f : a ⟶ b) :
    (TrihomCells.comp F G).gamma f = compGamma F G f :=
  TrihomCells.comp_gamma F G f

example {a b : S} (f : a ⟶ b) :
    (TrihomCells.comp F G).delta f = compDelta F G f :=
  TrihomCells.comp_delta F G f

example {a b c d : S} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    (TrihomCells.comp F G).omega f g h = compOmega F G f g h :=
  TrihomCells.comp_omega F G f g h

/-! ## Public naturality clients -/

example {a b : S} {f f' : a ⟶ b} (u : f ⟶ f') :
    (𝟙 ((TrihomCells.comp F G).toTrihomData.obj a) ◁ₜ
        (TrihomCells.comp F G).toTrihomData.map₂ u) ◁
          ((TrihomCells.comp F G).gamma f').hom ≫
        (TrihomCells.comp F G).toTrihomData.gammaTgtNat u =
      (TrihomCells.comp F G).toTrihomData.gammaSrcNat u ≫
        ((TrihomCells.comp F G).gamma f).hom ▷
          (TrihomCells.comp F G).toTrihomData.map₂ u :=
  (TrihomCells.comp F G).gamma_naturality u

example {a b : S} {f f' : a ⟶ b} (u : f ⟶ f') :
    (TrihomCells.comp F G).toTrihomData.map₂ u ◁
          ((TrihomCells.comp F G).delta f').hom ≫
        (TrihomCells.comp F G).toTrihomData.deltaTgtNat u =
      (TrihomCells.comp F G).toTrihomData.deltaSrcNat u ≫
        ((TrihomCells.comp F G).delta f).hom ▷
          (TrihomCells.comp F G).toTrihomData.map₂ (u ▷ₜ 𝟙 b) :=
  (TrihomCells.comp F G).delta_naturality u

example {a b c d : S}
    {f f' : a ⟶ b} {g g' : b ⟶ c} {h h' : c ⟶ d}
    (u₁ : f ⟶ f') (u₂ : g ⟶ g') (u₃ : h ⟶ h') :
    (((TrihomCells.comp F G).toTrihomData.map₂ u₁ ⊗ₜ
        (TrihomCells.comp F G).toTrihomData.map₂ u₂) ⊗ₜ
          (TrihomCells.comp F G).toTrihomData.map₂ u₃) ◁
        ((TrihomCells.comp F G).omega f' g' h').hom ≫
      (TrihomCells.comp F G).toTrihomData.omegaTgtNat u₁ u₂ u₃ =
    (TrihomCells.comp F G).toTrihomData.omegaSrcNat u₁ u₂ u₃ ≫
      ((TrihomCells.comp F G).omega f g h).hom ▷
        (TrihomCells.comp F G).toTrihomData.map₂ (u₁ ⊗ₜ (u₂ ⊗ₜ u₃)) :=
  (TrihomCells.comp F G).omega_naturality u₁ u₂ u₃

/-! ## Naturality projection lemmas -/

set_option backward.isDefEq.respectTransparency false in
example {a b : S} {f f' : a ⟶ b} (u : f ⟶ f') :
    let K := TrihomData.comp F.toTrihomData G.toTrihomData
    (K.map₂ u ◁ (compDelta F G f').hom) ≫ K.deltaTgtNat u =
      K.deltaSrcNat u ≫ (compDelta F G f).hom ▷ K.map₂ (u ▷ₜ 𝟙 b) :=
  compDelta_naturality F G u

set_option backward.isDefEq.respectTransparency false in
example {a b : S} {f f' : a ⟶ b} (u : f ⟶ f') :
    let K := TrihomData.comp F.toTrihomData G.toTrihomData
    (𝟙 (K.obj a) ◁ₜ K.map₂ u) ◁ ((TrihomCells.comp F G).gamma f').hom ≫
        K.gammaTgtNat u =
      K.gammaSrcNat u ≫ ((TrihomCells.comp F G).gamma f).hom ▷ K.map₂ u :=
  TrihomCells.comp_gamma_naturality F G u

set_option backward.isDefEq.respectTransparency false in
example {a b : S} {f f' : a ⟶ b} (u : f ⟶ f') :
    let K := TrihomData.comp F.toTrihomData G.toTrihomData
    (K.map₂ u ◁ ((TrihomCells.comp F G).delta f').hom) ≫ K.deltaTgtNat u =
      K.deltaSrcNat u ≫
        ((TrihomCells.comp F G).delta f).hom ▷ K.map₂ (u ▷ₜ 𝟙 b) :=
  TrihomCells.comp_delta_naturality F G u

set_option backward.isDefEq.respectTransparency false in
example {a b c d : S}
    {f f' : a ⟶ b} {g g' : b ⟶ c} {h h' : c ⟶ d}
    (u₁ : f ⟶ f') (u₂ : g ⟶ g') (u₃ : h ⟶ h') :
    let K := TrihomData.comp F.toTrihomData G.toTrihomData
    (((K.map₂ u₁ ⊗ₜ K.map₂ u₂) ⊗ₜ K.map₂ u₃) ◁
        ((TrihomCells.comp F G).omega f' g' h').hom) ≫
        K.omegaTgtNat u₁ u₂ u₃ =
      K.omegaSrcNat u₁ u₂ u₃ ≫
        ((TrihomCells.comp F G).omega f g h).hom ▷
          K.map₂ (u₁ ⊗ₜ (u₂ ⊗ₜ u₃)) :=
  TrihomCells.comp_omega_naturality F G u₁ u₂ u₃

example : TrihomCells S U := TrihomCells.comp F G

#print axioms CategoryTheory.Tricategory.TrihomCells.comp
#print axioms CategoryTheory.Tricategory.TrihomCells.comp_toTrihomData
#print axioms CategoryTheory.Tricategory.TrihomCells.comp_omega
#print axioms CategoryTheory.Tricategory.TrihomCells.comp_gamma
#print axioms CategoryTheory.Tricategory.TrihomCells.comp_delta
#print axioms CategoryTheory.Tricategory.TrihomCells.compDelta_naturality
#print axioms CategoryTheory.Tricategory.TrihomCells.comp_omega_naturality
#print axioms CategoryTheory.Tricategory.TrihomCells.comp_gamma_naturality
#print axioms CategoryTheory.Tricategory.TrihomCells.comp_delta_naturality

end CategoryTheory.Tricategory.TrihomCells.CompCellsTests
