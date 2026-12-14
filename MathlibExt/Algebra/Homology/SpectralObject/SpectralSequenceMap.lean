/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.SpectralObjectMapNaturality
public import MathlibExt.Algebra.Homology.SpectralObjectPageMap
public import Mathlib.Algebra.Homology.ShortComplex.Homology

/-!
# Spectral-sequence morphisms induced by spectral objects

The page maps of a spectral-object morphism commute with the successor-page
homology isomorphisms. They therefore define a spectral-sequence morphism,
with identity and composition inherited from the spectral-object maps.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits ComposableArrows

universe u v uI uK

namespace CategoryTheory.Abelian.SpectralObject

variable {A : Type u} [Category.{v} A] [Abelian A]
  {I : Type uI} [Preorder I] {K : Type uK}
  {c : ℤ → ComplexShape K} {r₀ : ℤ} {X Y Z : SpectralObject A I}

private theorem enlargedLeft_naturality (φ : X ⟶ Y)
    (i₀ i₁ i₂ i₃ i₄ : I) (h₀₁ : i₀ ≤ i₁) (h₁₂ : i₁ ≤ i₂)
    (h₂₃ : i₂ ≤ i₃) (h₃₄ : i₃ ≤ i₄) (n : ℤ) :
    Hom.EMap φ (homOfLE (h₀₁.trans h₁₂)) (homOfLE h₂₃) (homOfLE h₃₄)
        (n - 1) n (n + 1) ≫
        Y.mapFourδ₁Toδ₀' i₀ i₁ i₂ i₃ i₄ h₀₁ h₁₂ h₂₃ h₃₄ (n - 1) n (n + 1) =
      X.mapFourδ₁Toδ₀' i₀ i₁ i₂ i₃ i₄ h₀₁ h₁₂ h₂₃ h₃₄ (n - 1) n (n + 1) ≫
        Hom.EMap φ (homOfLE h₁₂) (homOfLE h₂₃) (homOfLE h₃₄) (n - 1) n (n + 1) :=
  (Hom.map_EMap φ (homOfLE (h₀₁.trans h₁₂)) (homOfLE h₂₃) (homOfLE h₃₄)
    (homOfLE h₁₂) (homOfLE h₂₃) (homOfLE h₃₄)
    (fourδ₁Toδ₀' i₀ i₁ i₂ i₃ i₄ h₀₁ h₁₂ h₂₃ h₃₄) (n - 1) n (n + 1)).symm

private theorem enlargedRight_naturality (φ : X ⟶ Y)
    (i₀ i₁ i₂ i₃ i₄ : I) (h₀₁ : i₀ ≤ i₁) (h₁₂ : i₁ ≤ i₂)
    (h₂₃ : i₂ ≤ i₃) (h₃₄ : i₃ ≤ i₄) (n : ℤ) :
    X.mapFourδ₄Toδ₃' i₀ i₁ i₂ i₃ i₄ h₀₁ h₁₂ h₂₃ h₃₄ (n - 1) n (n + 1) ≫
        Hom.EMap φ (homOfLE h₀₁) (homOfLE h₁₂) (homOfLE (h₂₃.trans h₃₄))
          (n - 1) n (n + 1) =
      Hom.EMap φ (homOfLE h₀₁) (homOfLE h₁₂) (homOfLE h₂₃) (n - 1) n (n + 1) ≫
        Y.mapFourδ₄Toδ₃' i₀ i₁ i₂ i₃ i₄ h₀₁ h₁₂ h₂₃ h₃₄ (n - 1) n (n + 1) :=
  Hom.map_EMap φ (homOfLE h₀₁) (homOfLE h₁₂) (homOfLE h₂₃)
    (homOfLE h₀₁) (homOfLE h₁₂) (homOfLE (h₂₃.trans h₃₄))
    (fourδ₄Toδ₃' i₀ i₁ i₂ i₃ i₄ h₀₁ h₁₂ h₂₃ h₃₄) (n - 1) n (n + 1)

unseal spectralSequence in
private theorem successorHomology_naturality (φ : X ⟶ Y)
    (data : SpectralSequenceDataCore I c r₀)
    [X.HasSpectralSequence data] [Y.HasSpectralSequence data]
    (r r' : ℤ) (pq : K) (hrr' : r + 1 = r') (hr : r₀ ≤ r) :
    HomologicalComplex.homologyMap (φ.spectralSequencePageMap data r hr) pq ≫
        ((Y.spectralSequence data).iso r r' pq hrr' hr).hom =
      ((X.spectralSequence data).iso r r' pq hrr' hr).hom ≫
        (φ.spectralSequencePageMap data r' (by omega)).f pq := by
  subst r'
  have hr' : r₀ ≤ r + 1 := by omega
  let pp := (c r).prev pq
  let nn := (c r).next pq
  let n := data.deg pq
  let hX := X.spectralSequenceHomologyData data r (r + 1) rfl hr pp pq nn rfl rfl
    (data.i₀ (r + 1) pq) (data.i₀ r pq) (data.i₁ pq) (data.i₂ pq)
    (data.i₃ r pq) (data.i₃ (r + 1) pq) rfl rfl rfl rfl rfl rfl
    (n - 1) n (n + 1) rfl (by omega) rfl
  let hY := Y.spectralSequenceHomologyData data r (r + 1) rfl hr pp pq nn rfl rfl
    (data.i₀ (r + 1) pq) (data.i₀ r pq) (data.i₁ pq) (data.i₂ pq)
    (data.i₃ r pq) (data.i₃ (r + 1) pq) rfl rfl rfl rfl rfl rfl
    (n - 1) n (n + 1) rfl (by omega) rfl
  let m : ((X.spectralSequence data).page r hr).sc' pp pq nn ⟶
      ((Y.spectralSequence data).page r hr).sc' pp pq nn :=
    { τ₁ := (φ.spectralSequencePageMap data r hr).f pp
      τ₂ := (φ.spectralSequencePageMap data r hr).f pq
      τ₃ := (φ.spectralSequencePageMap data r hr).f nn
      comm₁₂ := (φ.spectralSequencePageMap data r hr).comm pp pq
      comm₂₃ := (φ.spectralSequencePageMap data r hr).comm pq nn }
  let k : hX.left.K ⟶ hY.left.K :=
    Hom.EMap φ (homOfLE (data.le₀₁ (r + 1) pq hr')) (homOfLE (data.le₁₂ pq))
      (homOfLE (data.le₂₃ r pq hr)) (n - 1) n (n + 1)
  let h : hX.left.H ⟶ hY.left.H := (φ.spectralSequencePageMap data (r + 1) hr').f pq
  have h₀₀ : data.i₀ (r + 1) pq ≤ data.i₀ r pq :=
    data.antitone_i₀ r (r + 1) pq hr (by omega)
  have h₃₃ : data.i₃ r pq ≤ data.i₃ (r + 1) pq :=
    data.monotone_i₃ r (r + 1) pq hr (by omega)
  have hi : k ≫ hY.left.i = hX.left.i ≫ m.τ₂ := by
    simpa only [k, hX, hY, m, spectralSequenceHomologyData_left_i,
      spectralSequencePageXIso, SpectralSequence.pageXIso,
      eqToIso_refl, Iso.refl_inv, Category.comp_id,
      Hom.spectralSequencePageMap, Hom.pageMap, Hom.pageMapComponent] using
        enlargedLeft_naturality φ (data.i₀ (r + 1) pq) (data.i₀ r pq)
          (data.i₁ pq) (data.i₂ pq) (data.i₃ r pq) h₀₀
          (data.le₀₁ r pq hr) (data.le₁₂ pq) (data.le₂₃ r pq hr) n
  have hp : hX.left.π ≫ h = k ≫ hY.left.π := by
    simpa only [h, k, hX, hY, spectralSequenceHomologyData_left_π,
      Hom.spectralSequencePageMap, Hom.pageMap, Hom.pageMapComponent] using
        enlargedRight_naturality φ (data.i₀ (r + 1) pq) (data.i₁ pq)
          (data.i₂ pq) (data.i₃ r pq) (data.i₃ (r + 1) pq)
          (data.le₀₁ (r + 1) pq hr') (data.le₁₂ pq) (data.le₂₃ r pq hr) h₃₃ n
  let γ : ShortComplex.LeftHomologyMapData m hX.left hY.left :=
    { φK := k
      φH := h
      commi := hi
      commf' := by
        apply (cancel_mono hY.left.i).1
        simp only [Category.assoc, hi, ShortComplex.LeftHomologyData.f'_i_assoc,
          ShortComplex.LeftHomologyData.f'_i]
        exact m.comm₁₂.symm
      commπ := hp }
  simpa only [γ, h, m, hX, hY, spectralSequence,
    SpectralSequence.homologyIso, SpectralSequence.homologyIso',
    spectralSequenceHomologyData, SpectralSequence.pageXIso,
    Iso.trans_hom, Iso.symm_hom, eqToIso_refl, Iso.refl_inv, Category.comp_id] using
      γ.homologyMap_comm

/-- The page maps of a spectral-object morphism define a spectral-sequence morphism. -/
def Hom.spectralSequenceMap (φ : X ⟶ Y) (data : SpectralSequenceDataCore I c r₀)
    [X.HasSpectralSequence data] [Y.HasSpectralSequence data] :
    X.spectralSequence data ⟶ Y.spectralSequence data where
  hom r hr := φ.spectralSequencePageMap data r hr
  comm r r' pq hrr' hr := by
    exact successorHomology_naturality φ data r r' pq hrr' hr

/-- Each component is the corresponding spectral-object page map. -/
@[simp]
theorem Hom.spectralSequenceMap_hom (φ : X ⟶ Y) (data : SpectralSequenceDataCore I c r₀)
    [X.HasSpectralSequence data] [Y.HasSpectralSequence data]
    (r : ℤ) (hr : r₀ ≤ r) :
    (φ.spectralSequenceMap data).hom r hr = φ.spectralSequencePageMap data r hr := rfl

unseal spectralSequence in
/-- The induced spectral-sequence morphism preserves identities. -/
@[simp]
theorem Hom.spectralSequenceMap_id (data : SpectralSequenceDataCore I c r₀)
    [X.HasSpectralSequence data] :
    (𝟙 X).spectralSequenceMap data = 𝟙 (X.spectralSequence data) := by
  apply CategoryTheory.SpectralSequence.hom_ext
  intro r hr
  exact Hom.pageMap_id X data r hr

unseal spectralSequence in
/-- The induced spectral-sequence morphism preserves composition. -/
@[reassoc, simp]
theorem Hom.spectralSequenceMap_comp (φ : X ⟶ Y) (ψ : Y ⟶ Z)
    (data : SpectralSequenceDataCore I c r₀)
    [X.HasSpectralSequence data] [Y.HasSpectralSequence data] [Z.HasSpectralSequence data] :
    (φ ≫ ψ).spectralSequenceMap data =
      φ.spectralSequenceMap data ≫ ψ.spectralSequenceMap data := by
  apply CategoryTheory.SpectralSequence.hom_ext
  intro r hr
  exact Hom.pageMap_comp φ ψ data r hr

end CategoryTheory.Abelian.SpectralObject
