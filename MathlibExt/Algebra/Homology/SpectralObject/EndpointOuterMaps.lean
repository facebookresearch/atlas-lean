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

public import MathlibExt.Algebra.Homology.SpectralObject.EndpointWindowRepresentatives

/-!
# Outer-window maps and endpoint-padding charts

Keep the two inner cuts fixed and increase the outer cuts. The native
spectral-object window map retains the original bottom-to-cut
representative, by cycle-map and projection naturality.

When both windows satisfy their omitted-interval vanishings, their
actual endpoint-padding charts commute with this original map. The map
is consequently an isomorphism, earned from the two charts and their
literal representative equation.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

universe u v w

open CategoryTheory CategoryTheory.Limits CategoryTheory.ComposableArrows

namespace CategoryTheory.Abelian.SpectralObject

variable {C : Type u} [Category.{v} C] [Abelian C]
  {ι : Type w} [Preorder ι] [OrderBot ι] [OrderTop ι] (X : SpectralObject C ι)

/-- The actual native window map changing the two outer cuts and fixing the inner cuts. -/
def endpointOuterMap (n : ℤ) {i₀ i₁ i₂ i₃ j₀ j₃ : ι}
    (h₀₁ : i₀ ≤ i₁) (h₁₂ : i₁ ≤ i₂) (h₂₃ : i₂ ≤ i₃)
    (hj₀₁ : j₀ ≤ i₁) (h₂j₃ : i₂ ≤ j₃) (h₀ : i₀ ≤ j₀) (h₃ : i₃ ≤ j₃) :
    X.E (homOfLE h₀₁) (homOfLE h₁₂) (homOfLE h₂₃)
        (n - 1) n (n + 1) (by omega) (by omega) ⟶
      X.E (homOfLE hj₀₁) (homOfLE h₁₂) (homOfLE h₂j₃)
        (n - 1) n (n + 1) (by omega) (by omega) :=
  X.map (homOfLE h₀₁) (homOfLE h₁₂) (homOfLE h₂₃)
    (homOfLE hj₀₁) (homOfLE h₁₂) (homOfLE h₂j₃)
    (homMk₃ (homOfLE h₀) (𝟙 i₁) (𝟙 i₂) (homOfLE h₃)
      (by subsingleton) (by subsingleton) (by subsingleton))
    (n - 1) n (n + 1) (by omega) (by omega)

/-- Original bottom-to-cut representatives commute with the actual outer-window map. -/
@[reassoc]
theorem endpointStepToWindow_outerMap (n : ℤ) {i₀ i₁ i₂ i₃ j₀ j₃ : ι}
    (h₀₁ : i₀ ≤ i₁) (h₁₂ : i₁ ≤ i₂) (h₂₃ : i₂ ≤ i₃)
    (hj₀₁ : j₀ ≤ i₁) (h₂j₃ : i₂ ≤ j₃) (h₀ : i₀ ≤ j₀) (h₃ : i₃ ≤ j₃) :
    X.endpointStepToWindow n h₀₁ h₁₂ h₂₃ ≫
        X.endpointOuterMap n h₀₁ h₁₂ h₂₃ hj₀₁ h₂j₃ h₀ h₃ =
      X.endpointStepToWindow n hj₀₁ h₁₂ h₂j₃ := by
  let f := homOfLE h₀₁
  let g := homOfLE h₁₂
  let h := homOfLE h₂₃
  let f' := homOfLE hj₀₁
  let h' := homOfLE h₂j₃
  let fg := homOfLE (h₀₁.trans h₁₂)
  let fg' := homOfLE (hj₀₁.trans h₁₂)
  let γ₀ : mk₁ (homOfLE (bot_le : (⊥ : ι) ≤ i₂)) ⟶ mk₁ fg :=
    homMk₁ (homOfLE (bot_le : (⊥ : ι) ≤ i₀)) (𝟙 i₂) (by subsingleton)
  let γ₁ : mk₁ (homOfLE (bot_le : (⊥ : ι) ≤ i₂)) ⟶ mk₁ fg' :=
    homMk₁ (homOfLE (bot_le : (⊥ : ι) ≤ j₀)) (𝟙 i₂) (by subsingleton)
  let γ : mk₁ fg ⟶ mk₁ fg' := homMk₁ (homOfLE h₀) (𝟙 i₂) (by subsingleton)
  let α : mk₃ f g h ⟶ mk₃ f' g h' :=
    homMk₃ (homOfLE h₀) (𝟙 i₁) (𝟙 i₂) (homOfLE h₃)
      (by subsingleton) (by subsingleton) (by subsingleton)
  let β : mk₂ f g ⟶ mk₂ f' g :=
    homMk₂ (homOfLE h₀) (𝟙 i₁) (𝟙 i₂) (by subsingleton) (by subsingleton)
  change ((X.H n).map γ₀ ≫ X.toCycles f g fg (by subsingleton) n ≫
      X.πE f g h (n - 1) n (n + 1) (by omega) (by omega)) ≫
      X.map f g h f' g h' α (n - 1) n (n + 1) (by omega) (by omega) =
    (X.H n).map γ₁ ≫ X.toCycles f' g fg' (by subsingleton) n ≫
      X.πE f' g h' (n - 1) n (n + 1) (by omega) (by omega)
  simp only [Category.assoc]
  rw [X.πE_map f g h f' g h' α β (n - 1) n (n + 1)
      (by cat_disch) (by omega) (by omega),
    ← Category.assoc (X.toCycles f g fg (by subsingleton) n),
    X.toCycles_cyclesMap f g f' g fg (by subsingleton) fg' (by subsingleton)
      β γ n (by cat_disch) (by cat_disch)]
  simp only [Category.assoc]
  rw [← Category.assoc ((X.H n).map γ₀), ← (X.H n).map_comp,
    show γ₀ ≫ γ = γ₁ from Subsingleton.elim _ _]

/-- The actual outer-window map commutes with the two earned endpoint-padding charts. -/
@[reassoc]
theorem endpointOuterMap_padding (n : ℤ) {i₀ i₁ i₂ i₃ j₀ j₃ : ι}
    (h₀₁ : i₀ ≤ i₁) (h₁₂ : i₁ ≤ i₂) (h₂₃ : i₂ ≤ i₃)
    (hj₀₁ : j₀ ≤ i₁) (h₂j₃ : i₂ ≤ j₃) (h₀ : i₀ ≤ j₀) (h₃ : i₃ ≤ j₃)
    (hleft : IsZero ((X.H (n + 1)).obj (mk₁ (homOfLE (bot_le : (⊥ : ι) ≤ i₀)))))
    (hright : IsZero ((X.H (n - 1)).obj (mk₁ (homOfLE (le_top : i₃ ≤ (⊤ : ι))))))
    (hleft' : IsZero ((X.H (n + 1)).obj (mk₁ (homOfLE (bot_le : (⊥ : ι) ≤ j₀)))))
    (hright' : IsZero ((X.H (n - 1)).obj (mk₁ (homOfLE (le_top : j₃ ≤ (⊤ : ι)))))) :
    X.endpointOuterMap n h₀₁ h₁₂ h₂₃ hj₀₁ h₂j₃ h₀ h₃ ≫
        (X.finiteIntervalPaddingIso n hj₀₁ h₁₂ h₂j₃ hleft' hright').hom =
      (X.finiteIntervalPaddingIso n h₀₁ h₁₂ h₂₃ hleft hright).hom := by
  letI := X.endpointStepToWindow_epi n h₀₁ h₁₂ h₂₃ hleft hright
  apply (cancel_epi (X.endpointStepToWindow n h₀₁ h₁₂ h₂₃)).1
  rw [← Category.assoc, X.endpointStepToWindow_outerMap,
    X.endpointStepToWindow_padding, X.endpointStepToWindow_padding]

/-- The isomorphism earned for the actual outer-window map from its endpoint chart equation. -/
def endpointOuterIso (n : ℤ) {i₀ i₁ i₂ i₃ j₀ j₃ : ι}
    (h₀₁ : i₀ ≤ i₁) (h₁₂ : i₁ ≤ i₂) (h₂₃ : i₂ ≤ i₃)
    (hj₀₁ : j₀ ≤ i₁) (h₂j₃ : i₂ ≤ j₃) (h₀ : i₀ ≤ j₀) (h₃ : i₃ ≤ j₃)
    (hleft : IsZero ((X.H (n + 1)).obj (mk₁ (homOfLE (bot_le : (⊥ : ι) ≤ i₀)))))
    (hright : IsZero ((X.H (n - 1)).obj (mk₁ (homOfLE (le_top : i₃ ≤ (⊤ : ι))))))
    (hleft' : IsZero ((X.H (n + 1)).obj (mk₁ (homOfLE (bot_le : (⊥ : ι) ≤ j₀)))))
    (hright' : IsZero ((X.H (n - 1)).obj (mk₁ (homOfLE (le_top : j₃ ≤ (⊤ : ι)))))) :
    X.E (homOfLE h₀₁) (homOfLE h₁₂) (homOfLE h₂₃) (n - 1) n (n + 1) (by omega) (by omega) ≅
      X.E (homOfLE hj₀₁) (homOfLE h₁₂) (homOfLE h₂j₃) (n - 1) n (n + 1) (by omega) (by omega) :=
  X.finiteIntervalPaddingIso n h₀₁ h₁₂ h₂₃ hleft hright ≪≫
    (X.finiteIntervalPaddingIso n hj₀₁ h₁₂ h₂j₃ hleft' hright').symm

/-- The earned isomorphism has exactly the original native window map as its homomorphism. -/
@[reassoc]
theorem endpointOuterIso_hom (n : ℤ) {i₀ i₁ i₂ i₃ j₀ j₃ : ι}
    (h₀₁ : i₀ ≤ i₁) (h₁₂ : i₁ ≤ i₂) (h₂₃ : i₂ ≤ i₃)
    (hj₀₁ : j₀ ≤ i₁) (h₂j₃ : i₂ ≤ j₃) (h₀ : i₀ ≤ j₀) (h₃ : i₃ ≤ j₃)
    (hleft : IsZero ((X.H (n + 1)).obj (mk₁ (homOfLE (bot_le : (⊥ : ι) ≤ i₀)))))
    (hright : IsZero ((X.H (n - 1)).obj (mk₁ (homOfLE (le_top : i₃ ≤ (⊤ : ι))))))
    (hleft' : IsZero ((X.H (n + 1)).obj (mk₁ (homOfLE (bot_le : (⊥ : ι) ≤ j₀)))))
    (hright' : IsZero ((X.H (n - 1)).obj (mk₁ (homOfLE (le_top : j₃ ≤ (⊤ : ι)))))) :
    (X.endpointOuterIso n h₀₁ h₁₂ h₂₃ hj₀₁ h₂j₃ h₀ h₃ hleft hright hleft' hright').hom =
      X.endpointOuterMap n h₀₁ h₁₂ h₂₃ hj₀₁ h₂j₃ h₀ h₃ := by
  apply (cancel_mono (X.finiteIntervalPaddingIso n hj₀₁ h₁₂ h₂j₃ hleft' hright').hom).1
  simp only [endpointOuterIso, Iso.trans_hom, Iso.symm_hom,
    Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [X.endpointOuterMap_padding]

end CategoryTheory.Abelian.SpectralObject
