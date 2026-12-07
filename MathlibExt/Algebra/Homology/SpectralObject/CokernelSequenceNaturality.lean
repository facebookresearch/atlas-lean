/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Homology.SpectralObject.Page

/-!
# Naturality of the actual spectral-object quotient

The native quotient from interval homology to an `E` window factors
through native cycles. Naturality of that cycle factor and of the native
homology projection identifies its map under a change of window.
-/

@[expose] public noncomputable section

universe u v w vi

open CategoryTheory CategoryTheory.Limits CategoryTheory.ComposableArrows

namespace CategoryTheory.Abelian.SpectralObject

variable {C : Type u} [Category.{v} C] [Abelian C]
  {ι : Type w} [Category.{vi} ι] (X : SpectralObject C ι)
  {i₀ i₁ i₂ i₃ i₀' i₁' i₂' i₃' : ι}
  (f₁ : i₀ ⟶ i₁) (f₂ : i₁ ⟶ i₂) (f₃ : i₂ ⟶ i₃)
  (f₁₂ : i₀ ⟶ i₂) (h₁₂ : f₁ ≫ f₂ = f₁₂)
  (f₁' : i₀' ⟶ i₁') (f₂' : i₁' ⟶ i₂') (f₃' : i₂' ⟶ i₃')
  (f₁₂' : i₀' ⟶ i₂') (h₁₂' : f₁' ≫ f₂' = f₁₂')
  (α : mk₃ f₁ f₂ f₃ ⟶ mk₃ f₁' f₂' f₃')
  (γ : mk₁ f₁₂ ⟶ mk₁ f₁₂')
  (hγ₀ : γ.app 0 = α.app 0) (hγ₁ : γ.app 1 = α.app 2)

/-- The original interval homology map followed by the native target quotient equals
the original native quotient followed by the actual window map. -/
@[reassoc]
lemma cokernelSequenceE_g_naturality (n₀ n₁ n₂ : ℤ)
    (hn₁ : n₀ + 1 = n₁ := by lia) (hn₂ : n₁ + 1 = n₂ := by lia) :
    (X.cokernelSequenceE f₁ f₂ f₃ f₁₂ h₁₂ n₀ n₁ n₂ hn₁ hn₂).g ≫
        X.map f₁ f₂ f₃ f₁' f₂' f₃' α n₀ n₁ n₂ hn₁ hn₂ =
      (X.H n₁).map γ ≫
        (X.cokernelSequenceE f₁' f₂' f₃' f₁₂' h₁₂' n₀ n₁ n₂ hn₁ hn₂).g := by
  let β : mk₂ f₁ f₂ ⟶ mk₂ f₁' f₂' := homMk₂
    (α.app 0) (α.app 1) (α.app 2) (naturality' α 0 1) (naturality' α 1 2)
  have hπ : X.πE f₁ f₂ f₃ n₀ n₁ n₂ hn₁ hn₂ ≫
      X.map f₁ f₂ f₃ f₁' f₂' f₃' α n₀ n₁ n₂ hn₁ hn₂ =
    X.cyclesMap f₁ f₂ f₁' f₂' β n₁ ≫ X.πE f₁' f₂' f₃' n₀ n₁ n₂ hn₁ hn₂ :=
    X.πE_map f₁ f₂ f₃ f₁' f₂' f₃' α β n₀ n₁ n₂ rfl hn₁ hn₂
  have hZ : X.toCycles f₁ f₂ f₁₂ h₁₂ n₁ ≫ X.cyclesMap f₁ f₂ f₁' f₂' β n₁ =
      (X.H n₁).map γ ≫ X.toCycles f₁' f₂' f₁₂' h₁₂' n₁ :=
    X.toCycles_cyclesMap f₁ f₂ f₁₂ h₁₂ f₁' f₂' f₁₂' h₁₂' β γ n₁ hγ₀ hγ₁
  change (X.toCycles f₁ f₂ f₁₂ h₁₂ n₁ ≫ X.πE f₁ f₂ f₃ n₀ n₁ n₂ hn₁ hn₂) ≫
      X.map f₁ f₂ f₃ f₁' f₂' f₃' α n₀ n₁ n₂ hn₁ hn₂ = _
  rw [Category.assoc, hπ, ← Category.assoc, hZ]
  simp only [SpectralObject.cokernelSequenceE, Category.assoc]

end CategoryTheory.Abelian.SpectralObject

namespace CategoryTheory.Abelian.SpectralObject

variable {C : Type u} [Category.{v} C] [Abelian C] {ι : Type w} [Category.{vi} ι]
  (X : SpectralObject C ι) {i j : ι} (f : i ⟶ j)

/-- In the actual first-page window, both outer arrows are identities and the native
interval quotient followed by its native `H` coordinate is the identity. -/
@[reassoc]
lemma cokernelSequenceE_IdId_comp_EIsoH (n₀ n₁ n₂ : ℤ)
    (hn₁ : n₀ + 1 = n₁ := by lia) (hn₂ : n₁ + 1 = n₂ := by lia) :
    (X.cokernelSequenceE (𝟙 i) f (𝟙 j) f (by simp) n₀ n₁ n₂ hn₁ hn₂).g ≫
        (X.EIsoH f n₀ n₁ n₂ hn₁ hn₂).hom = 𝟙 ((X.H n₁).obj (mk₁ f)) := by
  rw [SpectralObject.cokernelSequenceE_g, ← X.cyclesIsoH_inv,
    ← X.cyclesIsoH_hom_EIsoH_inv]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id]

end CategoryTheory.Abelian.SpectralObject

namespace CategoryTheory.Abelian.SpectralObject

variable {C : Type u} [Category.{v} C] [Abelian C]
  {ι : Type w} [Preorder ι] (X : SpectralObject C ι)

/-- The native first-page coordinate identifies the original interval quotient followed
by lower padding with the original map from interval homology to the last interval. -/
@[reassoc]
lemma cokernelSequenceE_firstPage_projection {a b c : ι}
    (hab : a ≤ b) (hbc : b ≤ c) (n₀ n₁ n₂ : ℤ)
    (hn₁ : n₀ + 1 = n₁ := by lia) (hn₂ : n₁ + 1 = n₂ := by lia) :
    (X.cokernelSequenceE (homOfLE hab) (homOfLE hbc) (𝟙 c)
      (homOfLE (hab.trans hbc)) (by subsingleton) n₀ n₁ n₂ hn₁ hn₂).g ≫
        X.mapFourδ₁Toδ₀' a b b c c hab le_rfl hbc le_rfl n₀ n₁ n₂ hn₁ hn₂ ≫
          (X.EIsoH (homOfLE hbc) n₀ n₁ n₂ hn₁ hn₂).hom =
      (X.H n₁).map (twoδ₁Toδ₀ (homOfLE hab) (homOfLE hbc)
        (homOfLE (hab.trans hbc)) (by subsingleton)) := by
  let α := fourδ₁Toδ₀' a b b c c hab le_rfl hbc le_rfl
  let γ := twoδ₁Toδ₀ (homOfLE hab) (homOfLE hbc)
    (homOfLE (hab.trans hbc)) (by subsingleton)
  have h := X.cokernelSequenceE_g_naturality
    (homOfLE hab) (homOfLE hbc) (𝟙 c) (homOfLE (hab.trans hbc)) (by subsingleton)
    (𝟙 b) (homOfLE hbc) (𝟙 c) (homOfLE hbc) (by simp)
    α γ (by subsingleton) (by subsingleton) n₀ n₁ n₂ hn₁ hn₂
  change (X.cokernelSequenceE (homOfLE hab) (homOfLE hbc) (𝟙 c)
      (homOfLE (hab.trans hbc)) _ n₀ n₁ n₂ hn₁ hn₂).g ≫
        X.map (homOfLE hab) (homOfLE hbc) (𝟙 c)
          (𝟙 b) (homOfLE hbc) (𝟙 c) α n₀ n₁ n₂ hn₁ hn₂ ≫
            (X.EIsoH (homOfLE hbc) n₀ n₁ n₂ hn₁ hn₂).hom = _
  rw [reassoc_of% h, X.cokernelSequenceE_IdId_comp_EIsoH]
  exact Category.comp_id _

end CategoryTheory.Abelian.SpectralObject

