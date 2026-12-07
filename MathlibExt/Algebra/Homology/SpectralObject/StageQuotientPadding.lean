/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.SpectralObject.CokernelSequenceNaturality
public import MathlibExt.Algebra.Homology.SpectralObject.EndpointStabilization

/-!
# The original stage quotient under native endpoint padding

The native lower interval map and the actual finite-window quotient
commute with native endpoint padding. The result is the original
bottom-to-stage quotient into the endpoint interval.
-/

@[expose] public noncomputable section

universe u v w

open CategoryTheory CategoryTheory.Limits CategoryTheory.ComposableArrows

namespace CategoryTheory.Abelian.SpectralObject

variable {C : Type u} [Category.{v} C] [Abelian C]
  {ι : Type w} [Preorder ι] [OrderBot ι] [OrderTop ι]
  (X : SpectralObject C ι)

/-- The actual original stage quotient is preserved by both native endpoint-padding maps. -/
@[reassoc]
lemma stage_quotient_finiteIntervalPaddingIso
    (n : ℤ) {i₀ i₁ i₂ i₃ : ι} (h₀₁ : i₀ ≤ i₁) (h₁₂ : i₁ ≤ i₂) (h₂₃ : i₂ ≤ i₃)
    (hL : IsZero ((X.H (n + 1)).obj (mk₁ (homOfLE (bot_le : (⊥ : ι) ≤ i₀)))))
    (hR : IsZero ((X.H (n - 1)).obj (mk₁ (homOfLE (le_top : i₃ ≤ (⊤ : ι)))))) :
    (X.H n).map (twoδ₁Toδ₀ (homOfLE (bot_le : (⊥ : ι) ≤ i₀))
        (homOfLE (h₀₁.trans h₁₂)) (homOfLE (bot_le : (⊥ : ι) ≤ i₂)) (by subsingleton)) ≫
      (X.cokernelSequenceE (homOfLE h₀₁) (homOfLE h₁₂) (homOfLE h₂₃)
        (homOfLE (h₀₁.trans h₁₂)) (by subsingleton)
          (n - 1) n (n + 1) (by omega) (by omega)).g ≫
        (X.finiteIntervalPaddingIso n h₀₁ h₁₂ h₂₃ hL hR).hom =
      X.stableIntervalStepToStable n h₁₂ := by
  let L := X.isoMapFourδ₁Toδ₀' (⊥ : ι) i₀ i₁ i₂ i₃ bot_le h₀₁ h₁₂ h₂₃
    (n - 1) n (n + 1) hL (by omega) (by omega)
  let R := X.isoMapFourδ₄Toδ₃' (⊥ : ι) i₁ i₂ i₃ (⊤ : ι) bot_le h₁₂ h₂₃ le_top
    (n - 1) n (n + 1) hR (by omega) (by omega)
  let s := (X.cokernelSequenceE (homOfLE (bot_le : (⊥ : ι) ≤ i₁))
    (homOfLE h₁₂) (homOfLE h₂₃) (homOfLE (bot_le : (⊥ : ι) ≤ i₂))
      (by subsingleton) (n - 1) n (n + 1) (by omega) (by omega)).g
  have hleft : s ≫ L.hom =
      (X.H n).map (twoδ₁Toδ₀ (homOfLE (bot_le : (⊥ : ι) ≤ i₀))
        (homOfLE (h₀₁.trans h₁₂)) (homOfLE (bot_le : (⊥ : ι) ≤ i₂)) (by subsingleton)) ≫
      (X.cokernelSequenceE (homOfLE h₀₁) (homOfLE h₁₂) (homOfLE h₂₃)
        (homOfLE (h₀₁.trans h₁₂)) (by subsingleton)
          (n - 1) n (n + 1) (by omega) (by omega)).g :=
    X.cokernelSequenceE_g_naturality
      (homOfLE (bot_le : (⊥ : ι) ≤ i₁)) (homOfLE h₁₂) (homOfLE h₂₃)
      (homOfLE (bot_le : (⊥ : ι) ≤ i₂)) (by subsingleton)
      (homOfLE h₀₁) (homOfLE h₁₂) (homOfLE h₂₃)
      (homOfLE (h₀₁.trans h₁₂)) (by subsingleton)
      (fourδ₁Toδ₀' (⊥ : ι) i₀ i₁ i₂ i₃ bot_le h₀₁ h₁₂ h₂₃)
      (twoδ₁Toδ₀ (homOfLE (bot_le : (⊥ : ι) ≤ i₀))
        (homOfLE (h₀₁.trans h₁₂)) (homOfLE (bot_le : (⊥ : ι) ≤ i₂)) (by subsingleton))
      (by subsingleton) (by subsingleton) (n - 1) n (n + 1) (by omega) (by omega)
  have hright : s ≫ R.hom = X.stableIntervalStepToStable n h₁₂ := by
    have h := X.cokernelSequenceE_g_naturality
      (homOfLE (bot_le : (⊥ : ι) ≤ i₁)) (homOfLE h₁₂) (homOfLE h₂₃)
      (homOfLE (bot_le : (⊥ : ι) ≤ i₂)) (by subsingleton)
      (homOfLE (bot_le : (⊥ : ι) ≤ i₁)) (homOfLE h₁₂) (homOfLE (le_top : i₂ ≤ (⊤ : ι)))
      (homOfLE (bot_le : (⊥ : ι) ≤ i₂)) (by subsingleton)
      (fourδ₄Toδ₃' (⊥ : ι) i₁ i₂ i₃ (⊤ : ι) bot_le h₁₂ h₂₃ le_top)
      (𝟙 (mk₁ (homOfLE (bot_le : (⊥ : ι) ≤ i₂)))) (by subsingleton) (by subsingleton)
      (n - 1) n (n + 1) (by omega) (by omega)
    simpa only [Functor.map_id, Category.id_comp, stableIntervalStepToStable,
      stableIntervalCokernelSequence, stableIntervalLeft, stableIntervalMiddle,
      stableIntervalRight, stableIntervalLeftMiddle] using h
  simp only [finiteIntervalPaddingIso, Iso.trans_hom, Iso.symm_hom, Category.assoc]
  rw [← reassoc_of% hleft, Iso.hom_inv_id_assoc]
  exact hright

end CategoryTheory.Abelian.SpectralObject
