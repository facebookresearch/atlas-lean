/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExt.CategoryTheory.Tricategory.Morphism.Tritransformation.Cells

/-!
# Tritransformation modification data and naturality

The composition and unit modifications have their original endpoints and full
naturality squares, without imposing the axioms of a tritransformation.
-/

noncomputable section

open CategoryTheory Bicategory Pseudofunctor TricategoryStruct TricategoryData
open scoped Pseudofunctor.StrongTrans

namespace CategoryTheory.Tricategory

universe x₁ w₁ v₁ u₁ x₂ w₂ v₂ u₂

variable {S : Type u₁} [TricategoryData.{x₁, w₁, v₁, u₁} S]
  {T : Type u₂} [TricategoryData.{x₂, w₂, v₂, u₂} T]
  {F G : TrihomData S T} (K : TritransCells S T F G)

example {a b c : S} (f : a ⟶ b) (g : b ⟶ c) :
    K.toTritransData.piSrc f g ≅ K.toTritransData.piTgt f g := K.pi f g

example {a b c : S} {f f' : a ⟶ b} {g g' : b ⟶ c} (u : f ⟶ f') (v : g ⟶ g') :
    ((F.map₂ u ⊗ₜ F.map₂ v) ▷ₜ K.toTritransData.app c) ◁ (K.pi f' g').hom ≫
        K.toTritransData.piTgtNat u v =
      K.toTritransData.piSrcNat u v ≫ (K.pi f g).hom ▷
        (K.toTritransData.app a ◁ₜ G.map₂ (u ⊗ₜ v)) := K.pi_naturality u v

example (a : S) : K.toTritransData.mSrc a ≅ K.toTritransData.mTgt a := K.m a

example (a : S) : TritransData.TerminalModificationSquare (K.m a).hom := K.m_naturality a

example {a b : T} {p q : a ⟶ b} {m n : p ⟶ q} (Γ : m ⟶ n) :
    (𝟙 p ◁ Γ) ≫ (λ_ n).hom = (λ_ m).hom ≫ Γ := TritransData.terminalModificationSquare Γ

variable (θ : TritransData F G)

example {a b c : S} {f f' : a ⟶ b} {g g' : b ⟶ c} (u : f ⟶ f') (v : g ⟶ g') :
    ((F.map₂ u ⊗ₜ F.map₂ v) ▷ₜ θ.app c) ≫ θ.piSrc f' g' ⟶
      θ.piSrc f g ≫ (θ.app a ◁ₜ G.map₂ (u ⊗ₜ v)) := θ.piSrcNat u v

example {a b c : S} {f f' : a ⟶ b} {g g' : b ⟶ c} (u : f ⟶ f') (v : g ⟶ g') :
    ((F.map₂ u ⊗ₜ F.map₂ v) ▷ₜ θ.app c) ≫ θ.piTgt f' g' ⟶
      θ.piTgt f g ≫ (θ.app a ◁ₜ G.map₂ (u ⊗ₜ v)) := θ.piTgtNat u v

example {a b c d : T} {f f' : a ⟶ b} {g g' : b ⟶ c} {h h' : c ⟶ d}
    (u₁ : f ⟶ f') (u₂ : g ⟶ g') (u₃ : h ⟶ h') :
    (u₁ ⊗ₜ (u₂ ⊗ₜ u₃)) ≫ assoc₂Inv f' g' h' ≅
      assoc₂Inv f g h ≫ ((u₁ ⊗ₜ u₂) ⊗ₜ u₃) := TritransData.assocInvNat u₁ u₂ u₃

end CategoryTheory.Tricategory
