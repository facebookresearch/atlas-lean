/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Author: @toskua
module

public import MathlibExt.Algebra.Homology.SpectralObjectCokernelENaturality
public import Mathlib.Algebra.Homology.SpectralObject.Differentials

/-!
# Spectral-object morphisms and the original differentials

The original fixed-E cokernel presentation is epic. Its naturality and
the defining equation for the spectral-object differential therefore
show that the actual E-map commutes with the original differential.
At the first-page identity endpoints, the same map is the original
interval cohomology map through the native zero-differential homology
comparison. No spectral-sequence or convergence comparison is assumed.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.ComposableArrows

universe uC vC uI vI

namespace CategoryTheory.Abelian.SpectralObject.Hom

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {ι : Type uI} [Category.{vI} ι] {X Y : SpectralObject C ι}

/-- A morphism of spectral objects commutes with the actual original
five-arrow differential. The proof uses its original epic cokernel
presentation and the original connecting-map square. -/
@[reassoc]
theorem EMap_d (φ : X ⟶ Y)
    {i₀ i₁ i₂ i₃ i₄ i₅ : ι} (f₁ : i₀ ⟶ i₁) (f₂ : i₁ ⟶ i₂)
    (f₃ : i₂ ⟶ i₃) (f₄ : i₃ ⟶ i₄) (f₅ : i₄ ⟶ i₅)
    (n₀ n₁ n₂ n₃ : ℤ) (hn₁ : n₀ + 1 = n₁ := by omega)
    (hn₂ : n₁ + 1 = n₂ := by omega) (hn₃ : n₂ + 1 = n₃ := by omega) :
    EMap φ f₃ f₄ f₅ n₀ n₁ n₂ hn₁ hn₂ ≫
        Y.d f₁ f₂ f₃ f₄ f₅ n₀ n₁ n₂ n₃ hn₁ hn₂ hn₃ =
      X.d f₁ f₂ f₃ f₄ f₅ n₀ n₁ n₂ n₃ hn₁ hn₂ hn₃ ≫
        EMap φ f₁ f₂ f₃ n₁ n₂ n₃ hn₂ hn₃ := by
  let gX := (X.cokernelSequenceE f₃ f₄ f₅ (f₃ ≫ f₄) rfl n₀ n₁ n₂ hn₁ hn₂).g
  let gY := (Y.cokernelSequenceE f₃ f₄ f₅ (f₃ ≫ f₄) rfl n₀ n₁ n₂ hn₁ hn₂).g
  let hX := (X.cokernelSequenceE f₁ f₂ f₃ (f₁ ≫ f₂) rfl n₁ n₂ n₃ hn₂ hn₃).g
  let hY := (Y.cokernelSequenceE f₁ f₂ f₃ (f₁ ≫ f₂) rfl n₁ n₂ n₃ hn₂ hn₃).g
  have hδX : gX ≫ X.d f₁ f₂ f₃ f₄ f₅ n₀ n₁ n₂ n₃ hn₁ hn₂ hn₃ =
      X.δ (f₁ ≫ f₂) (f₃ ≫ f₄) n₁ n₂ hn₂ ≫ hX := by
    exact X.toCycles_πE_d f₁ f₂ f₃ f₄ f₅ _ rfl _ rfl n₀ n₁ n₂ n₃ hn₁ hn₂ hn₃
  have hδY : gY ≫ Y.d f₁ f₂ f₃ f₄ f₅ n₀ n₁ n₂ n₃ hn₁ hn₂ hn₃ =
      Y.δ (f₁ ≫ f₂) (f₃ ≫ f₄) n₁ n₂ hn₂ ≫ hY := by
    exact Y.toCycles_πE_d f₁ f₂ f₃ f₄ f₅ _ rfl _ rfl n₀ n₁ n₂ n₃ hn₁ hn₂ hn₃
  have hg : gX ≫ EMap φ f₃ f₄ f₅ n₀ n₁ n₂ hn₁ hn₂ =
      (φ.hom n₁).app (mk₁ (f₃ ≫ f₄)) ≫ gY :=
    cokernelSequenceE_g_EMap φ f₃ f₄ f₅ _ rfl n₀ n₁ n₂ hn₁ hn₂
  have hh : hX ≫ EMap φ f₁ f₂ f₃ n₁ n₂ n₃ hn₂ hn₃ =
      (φ.hom n₂).app (mk₁ (f₁ ≫ f₂)) ≫ hY :=
    cokernelSequenceE_g_EMap φ f₁ f₂ f₃ _ rfl n₁ n₂ n₃ hn₂ hn₃
  letI : Epi gX := inferInstanceAs
    (Epi (X.cokernelSequenceE f₃ f₄ f₅ (f₃ ≫ f₄) rfl n₀ n₁ n₂ hn₁ hn₂).g)
  apply (cancel_epi gX).mp
  calc
    _ = ((φ.hom n₁).app (mk₁ (f₃ ≫ f₄)) ≫ gY) ≫
        Y.d f₁ f₂ f₃ f₄ f₅ n₀ n₁ n₂ n₃ hn₁ hn₂ hn₃ := by
      rw [← Category.assoc, hg]
    _ = (φ.hom n₁).app (mk₁ (f₃ ≫ f₄)) ≫
        Y.δ (f₁ ≫ f₂) (f₃ ≫ f₄) n₁ n₂ hn₂ ≫ hY := by
      rw [Category.assoc, hδY]
    _ = (X.δ (f₁ ≫ f₂) (f₃ ≫ f₄) n₁ n₂ hn₂ ≫
        (φ.hom n₂).app (mk₁ (f₁ ≫ f₂))) ≫ hY := by
      rw [← Category.assoc, ← φ.comm n₁ n₂ hn₂ (f₁ ≫ f₂) (f₃ ≫ f₄)]
    _ = X.δ (f₁ ≫ f₂) (f₃ ≫ f₄) n₁ n₂ hn₂ ≫
        (hX ≫ EMap φ f₁ f₂ f₃ n₁ n₂ n₃ hn₂ hn₃) := by
      rw [Category.assoc, ← hh]
    _ = _ := by rw [← Category.assoc, ← hδX, Category.assoc]

/-- At the native identity endpoints, the actual E-map is the
original interval cohomology map under the native homology comparison.
This is the first-page chart, with no supplied edge map. -/
@[reassoc]
theorem EMap_EIsoH_hom (φ : X ⟶ Y) {i j : ι} (f : i ⟶ j)
    (n₀ n₁ n₂ : ℤ) (hn₁ : n₀ + 1 = n₁ := by omega)
    (hn₂ : n₁ + 1 = n₂ := by omega) :
    EMap φ (𝟙 i) f (𝟙 j) n₀ n₁ n₂ hn₁ hn₂ ≫
      (Y.EIsoH f n₀ n₁ n₂ hn₁ hn₂).hom =
    (X.EIsoH f n₀ n₁ n₂ hn₁ hn₂).hom ≫ (φ.hom n₁).app (mk₁ f) := by
  exact (ShortComplex.LeftHomologyMapData.ofZeros
    (shortComplexMap φ (𝟙 i) f (𝟙 j) n₀ n₁ n₂ hn₁ hn₂)
    (X.δ_eq_zero_of_isIso₂ f (𝟙 j) inferInstance n₀ n₁ hn₁)
    (X.δ_eq_zero_of_isIso₁ (𝟙 i) f inferInstance n₁ n₂ hn₂)
    (Y.δ_eq_zero_of_isIso₂ f (𝟙 j) inferInstance n₀ n₁ hn₁)
    (Y.δ_eq_zero_of_isIso₁ (𝟙 i) f inferInstance n₁ n₂ hn₂)).homologyMap_comm

end CategoryTheory.Abelian.SpectralObject.Hom
