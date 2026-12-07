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

public import MathlibExt.Algebra.Homology.SpectralObject.EndpointStabilization

/-!
# Endpoint-padding maps on interval representatives

For a spectral object and cuts `i₀ ≤ i₁ ≤ i₂ ≤ i₃`, restrict
`Hⁿ(⊥,i₂)` to `Hⁿ(i₀,i₂)`, lift it into the window cycles and
project to `Eⁿ(i₀,i₁,i₂,i₃)`. If the omitted lower interval is
zero in degree `n+1` and the omitted upper interval in degree `n-1`,
the existing endpoint-padding isomorphism sends this actual
representative to the native endpoint representative.

The equation is proved from the naturality of cycle lifts and window
projections under the two original endpoint maps. No representative
equation or endpoint comparison isomorphism is given as an assumption.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

universe u v w

open CategoryTheory CategoryTheory.Limits CategoryTheory.ComposableArrows

namespace CategoryTheory.Abelian.SpectralObject

variable {C : Type u} [Category.{v} C] [Abelian C]
  {ι : Type w} [Preorder ι] [OrderBot ι] [OrderTop ι]
  (X : SpectralObject C ι)

/-- The original bottom-to-cut representative in a window with finite upper endpoint. -/
abbrev bottomWindowRepresentative (n : ℤ) {i₁ i₂ i₃ : ι}
    (h₁₂ : i₁ ≤ i₂) (h₂₃ : i₂ ≤ i₃) :
    X.stableIntervalStep n i₂ ⟶
      X.E (homOfLE (bot_le : (⊥ : ι) ≤ i₁)) (homOfLE h₁₂) (homOfLE h₂₃)
        (n - 1) n (n + 1) (by omega) (by omega) :=
  X.toCycles (homOfLE (bot_le : (⊥ : ι) ≤ i₁)) (homOfLE h₁₂)
    (homOfLE (bot_le : (⊥ : ι) ≤ i₂)) (by subsingleton) n ≫
    X.πE (homOfLE (bot_le : (⊥ : ι) ≤ i₁)) (homOfLE h₁₂) (homOfLE h₂₃)
      (n - 1) n (n + 1) (by omega) (by omega)

/-- The original bottom-to-cut interval restricted to the finite window's cycle quotient. -/
def endpointStepToWindow (n : ℤ) {i₀ i₁ i₂ i₃ : ι}
    (h₀₁ : i₀ ≤ i₁) (h₁₂ : i₁ ≤ i₂) (h₂₃ : i₂ ≤ i₃) :
    X.stableIntervalStep n i₂ ⟶
      X.E (homOfLE h₀₁) (homOfLE h₁₂) (homOfLE h₂₃)
        (n - 1) n (n + 1) (by omega) (by omega) :=
  (X.H n).map (homMk₁ (homOfLE (bot_le : (⊥ : ι) ≤ i₀)) (𝟙 i₂)
    (by subsingleton)) ≫
    X.toCycles (homOfLE h₀₁) (homOfLE h₁₂) (homOfLE (h₀₁.trans h₁₂))
      (by subsingleton) n ≫
    X.πE (homOfLE h₀₁) (homOfLE h₁₂) (homOfLE h₂₃)
      (n - 1) n (n + 1) (by omega) (by omega)

/-- The original lower-endpoint map sends the bottom-window representative to the finite one. -/
@[reassoc]
theorem bottomWindowRepresentative_lowerMap (n : ℤ) {i₀ i₁ i₂ i₃ : ι}
    (h₀₁ : i₀ ≤ i₁) (h₁₂ : i₁ ≤ i₂) (h₂₃ : i₂ ≤ i₃) :
    bottomWindowRepresentative X n h₁₂ h₂₃ ≫
        X.mapFourδ₁Toδ₀' (⊥ : ι) i₀ i₁ i₂ i₃ bot_le h₀₁ h₁₂ h₂₃
          (n - 1) n (n + 1) (by omega) (by omega) =
      X.endpointStepToWindow n h₀₁ h₁₂ h₂₃ := by
  let f := homOfLE (bot_le : (⊥ : ι) ≤ i₁)
  let g := homOfLE h₁₂
  let h := homOfLE h₂₃
  let f' := homOfLE h₀₁
  let fg := homOfLE (bot_le : (⊥ : ι) ≤ i₂)
  let fg' := homOfLE (h₀₁.trans h₁₂)
  let α := fourδ₁Toδ₀' (⊥ : ι) i₀ i₁ i₂ i₃ bot_le h₀₁ h₁₂ h₂₃
  let β : mk₂ f g ⟶ mk₂ f' g :=
    homMk₂ (homOfLE (bot_le : (⊥ : ι) ≤ i₀)) (𝟙 i₁) (𝟙 i₂)
      (by subsingleton) (by subsingleton)
  let γ : mk₁ fg ⟶ mk₁ fg' :=
    homMk₁ (homOfLE (bot_le : (⊥ : ι) ≤ i₀)) (𝟙 i₂) (by subsingleton)
  change (X.toCycles f g fg (by subsingleton) n ≫
      X.πE f g h (n - 1) n (n + 1) (by omega) (by omega)) ≫
      X.map f g h f' g h α (n - 1) n (n + 1) (by omega) (by omega) =
    (X.H n).map γ ≫ X.toCycles f' g fg' (by subsingleton) n ≫
      X.πE f' g h (n - 1) n (n + 1) (by omega) (by omega)
  rw [Category.assoc,
    X.πE_map f g h f' g h α β (n - 1) n (n + 1)
      (by cat_disch) (by omega) (by omega),
    ← Category.assoc,
    X.toCycles_cyclesMap f g f' g fg (by subsingleton) fg' (by subsingleton)
      β γ n (by cat_disch) (by cat_disch), Category.assoc]

/-- The original upper-endpoint map sends the bottom-window representative to the endpoint one. -/
@[reassoc]
theorem bottomWindowRepresentative_upperMap (n : ℤ) {i₁ i₂ i₃ : ι}
    (h₁₂ : i₁ ≤ i₂) (h₂₃ : i₂ ≤ i₃) :
    bottomWindowRepresentative X n h₁₂ h₂₃ ≫
        X.mapFourδ₄Toδ₃' (⊥ : ι) i₁ i₂ i₃ (⊤ : ι) bot_le h₁₂ h₂₃ le_top
          (n - 1) n (n + 1) (by omega) (by omega) =
      X.stableIntervalStepToStable n h₁₂ := by
  let f := homOfLE (bot_le : (⊥ : ι) ≤ i₁)
  let g := homOfLE h₁₂
  let h := homOfLE h₂₃
  let h' := homOfLE (le_top : i₂ ≤ (⊤ : ι))
  let fg := homOfLE (bot_le : (⊥ : ι) ≤ i₂)
  let α := fourδ₄Toδ₃' (⊥ : ι) i₁ i₂ i₃ (⊤ : ι) bot_le h₁₂ h₂₃ le_top
  change (X.toCycles f g fg (by subsingleton) n ≫
      X.πE f g h (n - 1) n (n + 1) (by omega) (by omega)) ≫
      X.map f g h f g h' α (n - 1) n (n + 1) (by omega) (by omega) =
    X.toCycles f g fg (by subsingleton) n ≫
      X.πE f g h' (n - 1) n (n + 1) (by omega) (by omega)
  rw [Category.assoc,
    X.πE_map f g h f g h' α (𝟙 _) (n - 1) n (n + 1)
      (by cat_disch) (by omega) (by omega),
    X.cyclesMap_id, Category.id_comp]

/-- The earned endpoint-padding isomorphism retains the literal interval representative. -/
@[reassoc]
theorem endpointStepToWindow_padding (n : ℤ) {i₀ i₁ i₂ i₃ : ι}
    (h₀₁ : i₀ ≤ i₁) (h₁₂ : i₁ ≤ i₂) (h₂₃ : i₂ ≤ i₃)
    (hleft : IsZero ((X.H (n + 1)).obj (mk₁ (homOfLE (bot_le : (⊥ : ι) ≤ i₀)))))
    (hright : IsZero ((X.H (n - 1)).obj (mk₁ (homOfLE (le_top : i₃ ≤ (⊤ : ι)))))) :
    X.endpointStepToWindow n h₀₁ h₁₂ h₂₃ ≫
        (X.finiteIntervalPaddingIso n h₀₁ h₁₂ h₂₃ hleft hright).hom =
      X.stableIntervalStepToStable n h₁₂ := by
  let L := X.isoMapFourδ₁Toδ₀' (⊥ : ι) i₀ i₁ i₂ i₃ bot_le h₀₁ h₁₂ h₂₃
    (n - 1) n (n + 1) hleft (by omega) (by omega)
  let U := X.isoMapFourδ₄Toδ₃' (⊥ : ι) i₁ i₂ i₃ (⊤ : ι) bot_le h₁₂ h₂₃ le_top
    (n - 1) n (n + 1) hright (by omega) (by omega)
  change X.endpointStepToWindow n h₀₁ h₁₂ h₂₃ ≫ (L.inv ≫ U.hom) = _
  calc
    _ = (bottomWindowRepresentative X n h₁₂ h₂₃ ≫ L.hom) ≫ (L.inv ≫ U.hom) := by
      rw [bottomWindowRepresentative_lowerMap]
    _ = bottomWindowRepresentative X n h₁₂ h₂₃ ≫ U.hom := by
      simp only [Category.assoc, Iso.hom_inv_id_assoc]
    _ = X.stableIntervalStepToStable n h₁₂ :=
      X.bottomWindowRepresentative_upperMap n h₁₂ h₂₃

/-- Under the omitted-interval vanishings, the actual finite-window representative is epic. -/
theorem endpointStepToWindow_epi (n : ℤ) {i₀ i₁ i₂ i₃ : ι}
    (h₀₁ : i₀ ≤ i₁) (h₁₂ : i₁ ≤ i₂) (h₂₃ : i₂ ≤ i₃)
    (hleft : IsZero ((X.H (n + 1)).obj (mk₁ (homOfLE (bot_le : (⊥ : ι) ≤ i₀)))))
    (hright : IsZero ((X.H (n - 1)).obj (mk₁ (homOfLE (le_top : i₃ ≤ (⊤ : ι)))))) :
    Epi (X.endpointStepToWindow n h₀₁ h₁₂ h₂₃) := by
  have : Epi (X.endpointStepToWindow n h₀₁ h₁₂ h₂₃ ≫
      (X.finiteIntervalPaddingIso n h₀₁ h₁₂ h₂₃ hleft hright).hom) := by
    rw [X.endpointStepToWindow_padding]
    infer_instance
  exact epi_of_epi _ (X.finiteIntervalPaddingIso n h₀₁ h₁₂ h₂₃ hleft hright).hom

end CategoryTheory.Abelian.SpectralObject
