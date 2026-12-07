/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/


/-
Author: @toskua
-/

module

public import MathlibExt.CategoryTheory.Tricategory.Morphism.Trihomomorphism.Composition.GammaNaturality
public import MathlibExt.CategoryTheory.Tricategory.Morphism.Trihomomorphism.Composition.DeltaNaturality
public import MathlibExt.CategoryTheory.Tricategory.Morphism.Trihomomorphism.Composition.OmegaNaturality

/-!
# Trihomomorphism composition — composite cells

Gurski *An algebraic theory of tricategories*, Section 4.1 Proposition 4.1.1 (C2.1c).

Composite `TrihomCells` for `G ∘ F` from `TrihomData.comp`,
`compGamma` / `compDelta` / `compOmega` and their full naturalities.
-/

@[expose] public section

namespace CategoryTheory

open Bicategory Pseudofunctor TricategoryStruct TricategoryData TricategoryCells
open Tricategory.TrihomData
open scoped Pseudofunctor.StrongTrans

namespace Tricategory

namespace TrihomCells

universe x₁ w₁ v₁ u₁ x₂ w₂ v₂ u₂ x₃ w₃ v₃ u₃

variable {S : Type u₁} [TricategoryData.{x₁, w₁, v₁, u₁} S]
  {T : Type u₂} [TricategoryData.{x₂, w₂, v₂, u₂} T]
  {U : Type u₃} [TricategoryData.{x₃, w₃, v₃, u₃} U]

/-- Composite `TrihomCells` for `G ∘ F`, first `F` then `G`. -/
def comp (F : TrihomCells S T) (G : TrihomCells T U) : TrihomCells S U where
  toTrihomData := TrihomData.comp F.toTrihomData G.toTrihomData
  omega := compOmega F G
  omega_naturality := compOmega_naturality F G
  gamma := compGamma F G
  gamma_naturality := compGamma_naturality F G
  delta := compDelta F G
  delta_naturality := compDelta_naturality F G

@[simp] lemma comp_toTrihomData (F : TrihomCells S T) (G : TrihomCells T U) :
    (comp F G).toTrihomData = TrihomData.comp F.toTrihomData G.toTrihomData := rfl

@[simp] lemma comp_omega (F : TrihomCells S T) (G : TrihomCells T U)
    {a b c d : S} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    (comp F G).omega f g h = compOmega F G f g h := rfl

@[simp] lemma comp_gamma (F : TrihomCells S T) (G : TrihomCells T U)
    {a b : S} (f : a ⟶ b) :
    (comp F G).gamma f = compGamma F G f := rfl

@[simp] lemma comp_delta (F : TrihomCells S T) (G : TrihomCells T U)
    {a b : S} (f : a ⟶ b) :
    (comp F G).delta f = compDelta F G f := rfl

set_option backward.isDefEq.respectTransparency false in
/-- Composite `ω`-naturality through the assembled `omega` field. -/
lemma comp_omega_naturality (F : TrihomCells S T) (G : TrihomCells T U)
    {a b c d : S} {f f' : a ⟶ b} {g g' : b ⟶ c} {h h' : c ⟶ d}
    (u₁ : f ⟶ f') (u₂ : g ⟶ g') (u₃ : h ⟶ h') :
    let K := TrihomData.comp F.toTrihomData G.toTrihomData
    (((K.map₂ u₁ ⊗ₜ K.map₂ u₂) ⊗ₜ K.map₂ u₃) ◁
        ((comp F G).omega f' g' h').hom) ≫ K.omegaTgtNat u₁ u₂ u₃ =
      K.omegaSrcNat u₁ u₂ u₃ ≫
        ((comp F G).omega f g h).hom ▷ K.map₂ (u₁ ⊗ₜ (u₂ ⊗ₜ u₃)) := by
  exact compOmega_naturality F G u₁ u₂ u₃

set_option backward.isDefEq.respectTransparency false in
/-- Composite `γ`-naturality through the assembled `gamma` field. -/
lemma comp_gamma_naturality (F : TrihomCells S T) (G : TrihomCells T U)
    {a b : S} {f f' : a ⟶ b} (u : f ⟶ f') :
    let K := TrihomData.comp F.toTrihomData G.toTrihomData
    (𝟙 (K.obj a) ◁ₜ K.map₂ u) ◁ ((comp F G).gamma f').hom ≫
        K.gammaTgtNat u =
      K.gammaSrcNat u ≫ ((comp F G).gamma f).hom ▷ K.map₂ u := by
  exact compGamma_naturality F G u

set_option backward.isDefEq.respectTransparency false in
/-- Composite `δ`-naturality through the assembled `delta` field. -/
lemma comp_delta_naturality (F : TrihomCells S T) (G : TrihomCells T U)
    {a b : S} {f f' : a ⟶ b} (u : f ⟶ f') :
    let K := TrihomData.comp F.toTrihomData G.toTrihomData
    (K.map₂ u ◁ ((comp F G).delta f').hom) ≫ K.deltaTgtNat u =
      K.deltaSrcNat u ≫
        ((comp F G).delta f).hom ▷ K.map₂ (u ▷ₜ 𝟙 b) := by
  exact compDelta_naturality F G u

end TrihomCells

end Tricategory

end CategoryTheory
