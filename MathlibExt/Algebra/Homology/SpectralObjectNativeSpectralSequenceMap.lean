/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Author: @toskua
module

public import MathlibExt.Algebra.Homology.SpectralObjectNativePageMap
public import MathlibExt.Algebra.Homology.SpectralObjectMapNaturality
public import Mathlib.Algebra.Homology.SpectralObject.FirstPage

/-!
# Native spectral-sequence maps of spectral-object morphisms

The actual native homology presentation has cycles given by extending
the original left endpoint and homology given by extending both original
endpoints. The original E-map commutes with those endpoint maps. These
squares give left homology map data for the actual page map, hence its
compatibility with the original successor-page isomorphism.

The result is a morphism in the existing native category of spectral
sequences. Its first-page chart is the original interval cohomology map.
No convergence, Mittag–Leffler or graded comparison isomorphism is a premise.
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

/-- The original native successor homology data at the canonical
previous, middle and next positions, with its original endpoint charts. -/
abbrev nativeSuccessorHomologyData (X : SpectralObject C ι)
    [X.HasSpectralSequence data] (r r' : ℤ) (hrr' : r + 1 = r') (hr : r₀ ≤ r) (pq : κ) :
    (((X.spectralSequence data).page r hr).sc pq).HomologyData :=
  X.spectralSequenceHomologyData data r r' hrr' hr ((c r).prev pq) pq ((c r).next pq) rfl rfl
    (data.i₀ r' pq) (data.i₀ r pq) (data.i₁ pq) (data.i₂ pq) (data.i₃ r pq) (data.i₃ r' pq)
    rfl rfl rfl rfl rfl rfl (data.deg pq - 1) (data.deg pq) (data.deg pq + 1) rfl

/-- The original endpoint E-maps give actual homology map data for
the original native page map. No successor comparison is supplied. -/
theorem nativePageMap_homology_chart (φ : X ⟶ Y) (r r' : ℤ)
    (hrr' : r + 1 = r') (hr : r₀ ≤ r) (pq : κ) :
    HomologicalComplex.homologyMap (nativePageMap data φ r hr) pq ≫
        (nativeSuccessorHomologyData data Y r r' hrr' hr pq).left.homologyIso.hom =
      (nativeSuccessorHomologyData data X r r' hrr' hr pq).left.homologyIso.hom ≫
        EMap φ (homOfLE (data.le₀₁ r' pq)) (homOfLE (data.le₁₂ pq))
          (homOfLE (data.le₂₃ r' pq)) (data.deg pq - 1) (data.deg pq) (data.deg pq + 1) := by
  let hX := nativeSuccessorHomologyData data X r r' hrr' hr pq
  let hY := nativeSuccessorHomologyData data Y r r' hrr' hr pq
  let P := (HomologicalComplex.shortComplexFunctor C (c r) pq).map (nativePageMap data φ r hr)
  let a := EMap φ (homOfLE (data.le₀₁ r' pq)) (homOfLE (data.le₁₂ pq))
    (homOfLE (data.le₂₃ r pq)) (data.deg pq - 1) (data.deg pq) (data.deg pq + 1)
  let b := EMap φ (homOfLE (data.le₀₁ r' pq)) (homOfLE (data.le₁₂ pq))
    (homOfLE (data.le₂₃ r' pq)) (data.deg pq - 1) (data.deg pq) (data.deg pq + 1)
  let eX := X.spectralSequencePageXIso data r hr pq _ _ _ _ rfl rfl rfl rfl _ _ _ rfl
  let eY := Y.spectralSequencePageXIso data r hr pq _ _ _ _ rfl rfl rfl rfl _ _ _ rfl
  let iX := X.mapFourδ₁Toδ₀' (data.i₀ r' pq) (data.i₀ r pq) (data.i₁ pq)
    (data.i₂ pq) (data.i₃ r pq) (data.i₀_le r r' pq hrr' hr)
      (data.le₀₁ r pq) (data.le₁₂ pq) (data.le₂₃ r pq)
      (data.deg pq - 1) (data.deg pq) (data.deg pq + 1)
  let iY := Y.mapFourδ₁Toδ₀' (data.i₀ r' pq) (data.i₀ r pq) (data.i₁ pq)
    (data.i₂ pq) (data.i₃ r pq) (data.i₀_le r r' pq hrr' hr)
      (data.le₀₁ r pq) (data.le₁₂ pq) (data.le₂₃ r pq)
      (data.deg pq - 1) (data.deg pq) (data.deg pq + 1)
  have hiX : hX.left.i = iX ≫ eX.inv := by
    exact X.spectralSequenceHomologyData_left_i data r r' hrr' hr
      ((c r).prev pq) pq ((c r).next pq) rfl rfl _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl
      _ _ _ rfl
  have hiY : hY.left.i = iY ≫ eY.inv := by
    exact Y.spectralSequenceHomologyData_left_i data r r' hrr' hr
      ((c r).prev pq) pq ((c r).next pq) rfl rfl _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl
      _ _ _ rfl
  have hcomponent : P.τ₂ ≫ eY.hom = eX.hom ≫
      EMap φ (homOfLE (data.le₀₁ r pq)) (homOfLE (data.le₁₂ pq))
        (homOfLE (data.le₂₃ r pq)) (data.deg pq - 1) (data.deg pq) (data.deg pq + 1) :=
    nativePageComponent_chart data φ r hr pq _ _ _ _ rfl rfl rfl rfl _ _ _ rfl
  have hi : a ≫ hY.left.i = hX.left.i ≫ P.τ₂ := by
    apply (cancel_mono eY.hom).mp
    rw [hiX, hiY]
    simp only [Category.assoc, hcomponent, Iso.inv_hom_id_assoc, Iso.inv_hom_id,
      Category.comp_id]
    exact (map_EMap φ (homOfLE (data.le₀₁ r' pq)) (homOfLE (data.le₁₂ pq))
      (homOfLE (data.le₂₃ r pq)) (homOfLE (data.le₀₁ r pq)) (homOfLE (data.le₁₂ pq))
      (homOfLE (data.le₂₃ r pq))
      (fourδ₁Toδ₀' (data.i₀ r' pq) (data.i₀ r pq) (data.i₁ pq) (data.i₂ pq)
        (data.i₃ r pq) (data.i₀_le r r' pq hrr' hr) (data.le₀₁ r pq)
          (data.le₁₂ pq) (data.le₂₃ r pq)) _ _ _).symm
  have hπ : hX.left.π ≫ b = a ≫ hY.left.π := by
    change X.mapFourδ₄Toδ₃' (data.i₀ r' pq) (data.i₁ pq) (data.i₂ pq)
        (data.i₃ r pq) (data.i₃ r' pq) (data.le₀₁ r' pq) (data.le₁₂ pq)
        (data.le₂₃ r pq) (data.i₃_le r r' pq hrr' hr) _ _ _ ≫ b =
      a ≫ Y.mapFourδ₄Toδ₃' (data.i₀ r' pq) (data.i₁ pq) (data.i₂ pq)
        (data.i₃ r pq) (data.i₃ r' pq) (data.le₀₁ r' pq) (data.le₁₂ pq)
        (data.le₂₃ r pq) (data.i₃_le r r' pq hrr' hr) _ _ _
    exact map_EMap φ (homOfLE (data.le₀₁ r' pq)) (homOfLE (data.le₁₂ pq))
      (homOfLE (data.le₂₃ r pq)) (homOfLE (data.le₀₁ r' pq)) (homOfLE (data.le₁₂ pq))
      (homOfLE (data.le₂₃ r' pq))
      (fourδ₄Toδ₃' (data.i₀ r' pq) (data.i₁ pq) (data.i₂ pq) (data.i₃ r pq)
        (data.i₃ r' pq) (data.le₀₁ r' pq) (data.le₁₂ pq) (data.le₂₃ r pq)
          (data.i₃_le r r' pq hrr' hr)) _ _ _
  let γ : ShortComplex.LeftHomologyMapData P hX.left hY.left :=
    { φK := a
      φH := b
      commi := hi
      commf' := by
        apply (cancel_mono hY.left.i).mp
        calc
          _ = (hX.left.f' ≫ hX.left.i) ≫ P.τ₂ := by rw [Category.assoc, hi, ← Category.assoc]
          _ = (((X.spectralSequence data).page r hr).sc pq).f ≫ P.τ₂ := by
            rw [hX.left.f'_i]
          _ = P.τ₁ ≫ (((Y.spectralSequence data).page r hr).sc pq).f := P.comm₁₂.symm
          _ = _ := by rw [← hY.left.f'_i, Category.assoc]
      commπ := hπ }
  exact γ.homologyMap_comm

/-- The original native successor-page isomorphism retains the actual
selected homology presentation and original page chart. -/
theorem nativeSuccessorIso_chart (X : SpectralObject C ι) [X.HasSpectralSequence data]
    (r r' : ℤ) (hrr' : r + 1 = r') (hr : r₀ ≤ r) (pq : κ) :
    ((X.spectralSequence data).iso r r' pq hrr' hr).hom ≫
      (X.spectralSequencePageXIso data r' (by omega) pq _ _ _ _ rfl rfl rfl rfl _ _ _ rfl).hom =
    (nativeSuccessorHomologyData data X r r' hrr' hr pq).left.homologyIso.hom := by
  rw [X.spectralSequence_iso data r r' hrr' hr ((c r).prev pq) pq ((c r).next pq) rfl rfl
    _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl _ _ _ rfl]
  simp only [HomologicalComplex.homologyIsoSc'_eq_refl, Iso.trans_hom, Iso.refl_hom,
    Iso.symm_hom, Category.id_comp, Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- The actual native page map commutes with the actual original
successor-page homology isomorphism. This is proved from native homology
map data, rather than supplied as a spectral-sequence-map premise. -/
@[reassoc]
theorem nativePageMap_iso (φ : X ⟶ Y) (r r' : ℤ) (hrr' : r + 1 = r')
    (hr : r₀ ≤ r) (pq : κ) :
    HomologicalComplex.homologyMap (nativePageMap data φ r hr) pq ≫
        ((Y.spectralSequence data).iso r r' pq hrr' hr).hom =
      ((X.spectralSequence data).iso r r' pq hrr' hr).hom ≫
        (nativePageMap data φ r' (by omega)).f pq := by
  let eX := X.spectralSequencePageXIso data r' (by omega) pq _ _ _ _ rfl rfl rfl rfl _ _ _ rfl
  let eY := Y.spectralSequencePageXIso data r' (by omega) pq _ _ _ _ rfl rfl rfl rfl _ _ _ rfl
  have hc : (nativePageMap data φ r' (by omega)).f pq ≫ eY.hom = eX.hom ≫
      EMap φ (homOfLE (data.le₀₁ r' pq)) (homOfLE (data.le₁₂ pq))
        (homOfLE (data.le₂₃ r' pq)) (data.deg pq - 1) (data.deg pq) (data.deg pq + 1) :=
    nativePageComponent_chart data φ r' (by omega) pq _ _ _ _ rfl rfl rfl rfl _ _ _ rfl
  apply (cancel_mono eY.hom).mp
  calc
    _ = HomologicalComplex.homologyMap (nativePageMap data φ r hr) pq ≫
        (nativeSuccessorHomologyData data Y r r' hrr' hr pq).left.homologyIso.hom := by
      rw [Category.assoc, nativeSuccessorIso_chart]
    _ = (nativeSuccessorHomologyData data X r r' hrr' hr pq).left.homologyIso.hom ≫
        EMap φ (homOfLE (data.le₀₁ r' pq)) (homOfLE (data.le₁₂ pq))
          (homOfLE (data.le₂₃ r' pq)) _ _ _ := nativePageMap_homology_chart data φ r r' hrr' hr pq
    _ = _ := by rw [Category.assoc, hc, ← Category.assoc, nativeSuccessorIso_chart]

/-- The actual morphism in the existing native spectral-sequence category. -/
def nativeSpectralSequenceMap (φ : X ⟶ Y) : X.spectralSequence data ⟶ Y.spectralSequence data where
  hom r hr := nativePageMap data φ r hr
  comm r r' pq hrr' hr := nativePageMap_iso data φ r r' hrr' hr pq

/-- The native spectral-sequence construction preserves identities. -/
@[simp]
theorem nativeSpectralSequenceMap_id : nativeSpectralSequenceMap data (𝟙 X) = 𝟙 _ := by
  apply CategoryTheory.SpectralSequence.hom_ext
  intro r hr
  exact nativePageMap_id data r hr

/-- The native spectral-sequence construction preserves composition. -/
@[reassoc]
theorem nativeSpectralSequenceMap_comp (φ : X ⟶ Y) (ψ : Y ⟶ Z) :
    nativeSpectralSequenceMap data (φ ≫ ψ) =
      nativeSpectralSequenceMap data φ ≫ nativeSpectralSequenceMap data ψ := by
  apply CategoryTheory.SpectralSequence.hom_ext
  intro r hr
  exact nativePageMap_comp data φ ψ r hr

section FirstPage

variable [data.HasFirstPageComputation]

/-- The actual first-page map is the original interval cohomology map
through the actual native first-page comparisons. -/
@[reassoc]
theorem nativeSpectralSequenceMap_firstPage (φ : X ⟶ Y) (pq : κ)
    (i₁ i₂ : ι) (hi₁ : i₁ = data.i₁ pq) (hi₂ : i₂ = data.i₂ pq)
    (n : ℤ) (hn : n = data.deg pq) :
    ((nativeSpectralSequenceMap data φ).hom r₀).f pq ≫
      (Y.spectralSequenceFirstPageXIso data pq i₁ i₂ hi₁ hi₂ n hn).hom =
    (X.spectralSequenceFirstPageXIso data pq i₁ i₂ hi₁ hi₂ n hn).hom ≫
      (φ.hom n).app (mk₁ (homOfLE (data.le₁₂' pq hi₁ hi₂))) := by
  rw [Y.spectralSequenceFirstPageXIso_hom data pq i₁ i₂ hi₁ hi₂ (n - 1) n (n + 1) hn,
    X.spectralSequenceFirstPageXIso_hom data pq i₁ i₂ hi₁ hi₂ (n - 1) n (n + 1) hn]
  change nativePageComponent data φ r₀ le_rfl pq ≫ _ = _
  rw [← Category.assoc, nativePageComponent_chart]
  simp only [Category.assoc]
  rw [EMap_EIsoH_hom]

end FirstPage

end CategoryTheory.Abelian.SpectralObject.Hom

namespace CategoryTheory.Abelian.SpectralObject

variable {C : Type uC} [Category.{vC} C] [Abelian C]

/-- The native E₂ construction on extended-integer spectral objects
is a functor to the existing native category of E₂ spectral sequences. -/
def nativeE₂SpectralSequenceFunctor : SpectralObject C EInt ⥤ E₂CohomologicalSpectralSequence C where
  obj X := X.E₂SpectralSequence
  map φ := Hom.nativeSpectralSequenceMap coreE₂Cohomological φ
  map_id X := Hom.nativeSpectralSequenceMap_id coreE₂Cohomological
  map_comp φ ψ := Hom.nativeSpectralSequenceMap_comp coreE₂Cohomological φ ψ

end CategoryTheory.Abelian.SpectralObject
