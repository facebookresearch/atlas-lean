/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Authors: @toskua
module

public import MathlibExt.Algebra.Homology.SpectralObjectMap
public import MathlibExt.Algebra.Homology.SpectralObject.NativeSpectralSequenceMap
public import Mathlib.Algebra.Homology.SpectralObject.FirstPage
public import Mathlib.Algebra.Homology.SpectralObject.Page
public import Mathlib.Algebra.Homology.ShortComplex.LeftHomology

/-! # Naturality of the native identity-ended first-page chart -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.ComposableArrows

namespace CategoryTheory.Abelian.SpectralObject

section Interval

variable {C ι : Type*} [Category* C] [Abelian C] [Category* ι]
  {X Y : SpectralObject C ι}

/-- A spectral-object morphism preserves the actual native chart from the
identity-ended `E` object to its middle interval homology. -/
theorem Hom.firstPageEMap_EIsoH_hom (φ : X ⟶ Y) {i j : ι} (f : i ⟶ j)
    (n₀ n₁ n₂ : ℤ) (hn₁ : n₀ + 1 = n₁) (hn₂ : n₁ + 1 = n₂) :
    Hom.EMap φ (𝟙 i) f (𝟙 j) n₀ n₁ n₂ hn₁ hn₂ ≫
        (Y.EIsoH f n₀ n₁ n₂ hn₁ hn₂).hom =
      (X.EIsoH f n₀ n₁ n₂ hn₁ hn₂).hom ≫ (φ.hom n₁).app (mk₁ f) := by
  simpa only [Hom.EMap, EIsoH, homologyDataIdId, Hom.shortComplexMap] using
    (ShortComplex.LeftHomologyMapData.ofZeros
      (Hom.shortComplexMap φ (𝟙 i) f (𝟙 j) n₀ n₁ n₂ hn₁ hn₂)
      (X.δ_eq_zero_of_isIso₂ f (𝟙 j) inferInstance n₀ n₁ hn₁)
      (X.δ_eq_zero_of_isIso₁ (𝟙 i) f inferInstance n₁ n₂ hn₂)
      (Y.δ_eq_zero_of_isIso₂ f (𝟙 j) inferInstance n₀ n₁ hn₁)
      (Y.δ_eq_zero_of_isIso₁ (𝟙 i) f inferInstance n₁ n₂ hn₂)).homologyMap_comm

end Interval

section ActualPage

variable {C ι : Type*} [Category* C] [Abelian C] [Preorder ι]
  {X Y : SpectralObject C ι} {κ : Type*} {c : ℤ → ComplexShape κ} {r₀ : ℤ}
  (data : SpectralSequenceDataCore ι c r₀) [data.HasFirstPageComputation]
  [X.HasSpectralSequence data] [Y.HasSpectralSequence data]

/-- An actual native sequence morphism preserves its first-page interval reader. -/
theorem Hom.spectralSequenceFirstPageXIso_hom (φ : X ⟶ Y) (pq : κ) :
    ((φ.nativeSpectralSequenceMap data).hom r₀ (by rfl)).f pq ≫
        (Y.spectralSequenceFirstPageXIso data pq (data.i₁ pq) (data.i₂ pq)
          rfl rfl (data.deg pq) rfl).hom =
      (X.spectralSequenceFirstPageXIso data pq (data.i₁ pq) (data.i₂ pq)
          rfl rfl (data.deg pq) rfl).hom ≫
        (φ.hom (data.deg pq)).app (mk₁ (homOfLE (data.le₁₂ pq))) := by
  have hp₀ := Hom.spectralSequencePageMap_f φ data r₀ (by rfl) pq
  simp only [Hom.pageMapComponent, data.hi₀₁, ← data.hi₂₃] at hp₀
  have hp := congrArg
    (fun f => f ≫ (Y.EIsoH (homOfLE (data.le₁₂ pq))
      (data.deg pq - 1) (data.deg pq) (data.deg pq + 1) (by omega) (by rfl)).hom) hp₀
  simp only [Category.assoc] at hp
  rw [Hom.firstPageEMap_EIsoH_hom] at hp
  simpa only [Hom.nativeSpectralSequenceMap_hom, spectralSequenceFirstPageXIso_hom,
    data.hi₀₁, ← data.hi₂₃, Category.assoc] using hp

end ActualPage

end CategoryTheory.Abelian.SpectralObject
