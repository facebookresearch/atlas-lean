/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Author: @toskua
module

public import MathlibExt.Algebra.Homology.SpectralObjectDifferentialMap
public import Mathlib.Algebra.Homology.SpectralObject.SpectralSequence

/-!
# Actual native page maps from morphisms of spectral objects

A morphism of spectral objects maps every native page by the original
E-map through the original native page charts. The five-arrow differential
square proves that these components are maps of the actual page complexes.
Identity and composition are retained, with all original indices and
degree transports. No new page objects or differential choices are made.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.ComposableArrows

universe uC vC uI uK

namespace CategoryTheory.Abelian.SpectralObject.Hom

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {ι : Type uI} [Preorder ι] {κ : Type uK}
  {c : ℤ → ComplexShape κ} {r₀ : ℤ}
  (data : SpectralSequenceDataCore ι c r₀)
  {X Y Z : SpectralObject C ι}
  [X.HasSpectralSequence data] [Y.HasSpectralSequence data] [Z.HasSpectralSequence data]

private def nativePageTermIso (X : SpectralObject C ι) [X.HasSpectralSequence data]
    (r : ℤ) (hr : r₀ ≤ r) (pq : κ) :
    ((X.spectralSequence data).page r hr).X pq ≅
      X.E (homOfLE (data.le₀₁ r pq)) (homOfLE (data.le₁₂ pq))
        (homOfLE (data.le₂₃ r pq)) (data.deg pq - 1) (data.deg pq) (data.deg pq + 1) :=
  X.spectralSequencePageXIso data r hr pq _ _ _ _ rfl rfl rfl rfl _ _ _ rfl

/-- The component is the original E-map in the original native page charts. -/
def nativePageComponent (φ : X ⟶ Y) (r : ℤ) (hr : r₀ ≤ r) (pq : κ) :
    ((X.spectralSequence data).page r hr).X pq ⟶
      ((Y.spectralSequence data).page r hr).X pq :=
  (nativePageTermIso data X r hr pq).hom ≫
    EMap φ (homOfLE (data.le₀₁ r pq)) (homOfLE (data.le₁₂ pq))
      (homOfLE (data.le₂₃ r pq)) (data.deg pq - 1) (data.deg pq) (data.deg pq + 1) ≫
        (nativePageTermIso data Y r hr pq).inv

/-- The component retains any original native page chart with the
actual index and degree equalities made explicit. -/
@[reassoc]
theorem nativePageComponent_chart (φ : X ⟶ Y) (r : ℤ) (hr : r₀ ≤ r) (pq : κ)
    (i₀ i₁ i₂ i₃ : ι) (h₀ : i₀ = data.i₀ r pq) (h₁ : i₁ = data.i₁ pq)
    (h₂ : i₂ = data.i₂ pq) (h₃ : i₃ = data.i₃ r pq)
    (n₀ n₁ n₂ : ℤ) (h : n₁ = data.deg pq)
    (hn₁ : n₀ + 1 = n₁ := by omega) (hn₂ : n₁ + 1 = n₂ := by omega) :
    nativePageComponent data φ r hr pq ≫
      (Y.spectralSequencePageXIso data r hr pq i₀ i₁ i₂ i₃ h₀ h₁ h₂ h₃
        n₀ n₁ n₂ h hn₁ hn₂).hom =
    (X.spectralSequencePageXIso data r hr pq i₀ i₁ i₂ i₃ h₀ h₁ h₂ h₃
        n₀ n₁ n₂ h hn₁ hn₂).hom ≫
      EMap φ (homOfLE (data.le₀₁' r hr pq h₀ h₁)) (homOfLE (data.le₁₂' pq h₁ h₂))
        (homOfLE (data.le₂₃' r hr pq h₂ h₃)) n₀ n₁ n₂ hn₁ hn₂ := by
  obtain rfl : n₀ = n₁ - 1 := by omega
  subst h hn₂ h₀ h₁ h₂ h₃
  dsimp only [nativePageComponent, nativePageTermIso]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- The actual native page components commute with the actual native
page differential through the proved original five-arrow differential square. -/
@[reassoc]
theorem nativePageComponent_d (φ : X ⟶ Y) (r : ℤ) (hr : r₀ ≤ r)
    (pq pq' : κ) (hpq : (c r).Rel pq pq') :
    nativePageComponent data φ r hr pq ≫ ((Y.spectralSequence data).page r hr).d pq pq' =
      ((X.spectralSequence data).page r hr).d pq pq' ≫ nativePageComponent data φ r hr pq' := by
  let f₁ := homOfLE (data.le₀₁ r pq')
  let f₂ := homOfLE (data.le₁₂' pq' rfl (data.hc₀₂ r pq pq' hpq))
  let f₃ := homOfLE (data.le₀₁ r pq)
  let f₄ := homOfLE (data.le₁₂ pq)
  let f₅ := homOfLE (data.le₂₃ r pq)
  let eX := nativePageTermIso data X r hr pq
  let eY := nativePageTermIso data Y r hr pq
  let tX := X.spectralSequencePageXIso data r hr pq'
    (data.i₀ r pq') (data.i₁ pq') (data.i₀ r pq) (data.i₁ pq)
    rfl rfl (data.hc₀₂ r pq pq' hpq) (data.hc₁₃ r pq pq' hpq)
    (data.deg pq) (data.deg pq + 1) (data.deg pq + 2) (data.hc r pq pq' hpq)
  let tY := Y.spectralSequencePageXIso data r hr pq'
    (data.i₀ r pq') (data.i₁ pq') (data.i₀ r pq) (data.i₁ pq)
    rfl rfl (data.hc₀₂ r pq pq' hpq) (data.hc₁₃ r pq pq' hpq)
    (data.deg pq) (data.deg pq + 1) (data.deg pq + 2) (data.hc r pq pq' hpq)
  let dX := X.d f₁ f₂ f₃ f₄ f₅
    (data.deg pq - 1) (data.deg pq) (data.deg pq + 1) (data.deg pq + 2)
  let dY := Y.d f₁ f₂ f₃ f₄ f₅
    (data.deg pq - 1) (data.deg pq) (data.deg pq + 1) (data.deg pq + 2)
  let a := EMap φ f₃ f₄ f₅ (data.deg pq - 1) (data.deg pq) (data.deg pq + 1)
  let b := EMap φ f₁ f₂ f₃ (data.deg pq) (data.deg pq + 1) (data.deg pq + 2)
  have hdX : ((X.spectralSequence data).page r hr).d pq pq' = eX.hom ≫ dX ≫ tX.inv :=
    X.spectralSequence_page_d_eq data r hr pq pq' hpq f₁ f₂ f₃ f₄ f₅
      rfl rfl rfl rfl rfl rfl _ _ _ _ rfl
  have hdY : ((Y.spectralSequence data).page r hr).d pq pq' = eY.hom ≫ dY ≫ tY.inv :=
    Y.spectralSequence_page_d_eq data r hr pq pq' hpq f₁ f₂ f₃ f₄ f₅
      rfl rfl rfl rfl rfl rfl _ _ _ _ rfl
  have ha : nativePageComponent data φ r hr pq ≫ eY.hom = eX.hom ≫ a :=
    nativePageComponent_chart data φ r hr pq _ _ _ _ rfl rfl rfl rfl _ _ _ rfl
  have hb : nativePageComponent data φ r hr pq' ≫ tY.hom = tX.hom ≫ b :=
    nativePageComponent_chart data φ r hr pq' _ _ _ _ rfl rfl
      (data.hc₀₂ r pq pq' hpq) (data.hc₁₃ r pq pq' hpq) _ _ _ (data.hc r pq pq' hpq)
  have hd : a ≫ dY = dX ≫ b := EMap_d φ f₁ f₂ f₃ f₄ f₅ _ _ _ _
  apply (cancel_mono tY.hom).mp
  calc
    _ = eX.hom ≫ a ≫ dY := by
      rw [hdY]
      simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
      rw [← Category.assoc, ha, Category.assoc]
    _ = eX.hom ≫ dX ≫ b := by rw [Category.assoc, hd]
    _ = _ := by
      rw [hdX]
      simp only [Category.assoc, hb, Iso.inv_hom_id_assoc]

/-- A morphism of spectral objects maps the actual native page complex. -/
def nativePageMap (φ : X ⟶ Y) (r : ℤ) (hr : r₀ ≤ r) :
    (X.spectralSequence data).page r hr ⟶ (Y.spectralSequence data).page r hr where
  f pq := nativePageComponent data φ r hr pq
  comm' pq pq' hpq := nativePageComponent_d data φ r hr pq pq' hpq

/-- Native page maps preserve identities through the original E-map identity. -/
@[simp]
theorem nativePageMap_id (r : ℤ) (hr : r₀ ≤ r) :
    nativePageMap data (𝟙 X) r hr = 𝟙 _ := by
  ext pq
  simp only [nativePageMap, nativePageComponent, EMap_id,
    Category.id_comp, Iso.hom_inv_id, HomologicalComplex.id_f]

/-- Native page maps preserve composition, with the original middle chart cancelled. -/
@[reassoc]
theorem nativePageMap_comp (φ : X ⟶ Y) (ψ : Y ⟶ Z) (r : ℤ) (hr : r₀ ≤ r) :
    nativePageMap data (φ ≫ ψ) r hr = nativePageMap data φ r hr ≫ nativePageMap data ψ r hr := by
  ext pq
  simp only [nativePageMap, nativePageComponent, EMap_comp,
    HomologicalComplex.comp_f, Category.assoc, Iso.inv_hom_id_assoc]

end CategoryTheory.Abelian.SpectralObject.Hom
