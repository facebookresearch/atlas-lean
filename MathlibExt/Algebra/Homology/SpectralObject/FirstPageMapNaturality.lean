/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.SpectralObjectPageMap
public import Mathlib.Algebra.Homology.SpectralObject.FirstPage

import all Mathlib.Algebra.Homology.SpectralObject.SpectralSequence

/-!
# Naturality of the first-page interval comparison

A morphism of spectral objects preserves the first-page comparison with
interval cohomology. The identity-endpoint homology data computes the map
before the original page and interval isomorphisms are applied.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.ComposableArrows

universe u v uI uκ

namespace CategoryTheory.Abelian.SpectralObject

variable {C : Type u} [Category.{v} C] [Abelian C]
  {ι : Type uI} [Preorder ι] {X Y : SpectralObject C ι}

private theorem EMap_EIsoH (φ : X ⟶ Y) {i j : ι} (f : i ⟶ j) (n : ℤ) :
    φ.EMap (𝟙 i) f (𝟙 j) (n - 1) n (n + 1) (by omega) rfl ≫
        (Y.EIsoH f (n - 1) n (n + 1) (by omega) rfl).hom =
      (X.EIsoH f (n - 1) n (n + 1) (by omega) rfl).hom ≫ (φ.hom n).app (mk₁ f) := by
  exact (ShortComplex.LeftHomologyMapData.ofZeros
    (φ.shortComplexMap (𝟙 i) f (𝟙 j) (n - 1) n (n + 1) (by omega) rfl) ..).homologyMap_comm

variable {κ : Type uκ} {c : ℤ → ComplexShape κ} {r₀ : ℤ}
  (data : SpectralSequenceDataCore ι c r₀) [data.HasFirstPageComputation]
  [X.HasSpectralSequence data] [Y.HasSpectralSequence data]

unseal spectralSequence in
/-- The first-page map is the original interval cohomology map under the canonical comparison. -/
@[reassoc]
theorem Hom.spectralSequenceFirstPageXIso_naturality (φ : X ⟶ Y) (pq : κ)
    (i₁ i₂ : ι) (hi₁ : i₁ = data.i₁ pq) (hi₂ : i₂ = data.i₂ pq)
    (n : ℤ) (hn : n = data.deg pq) :
    (φ.spectralSequencePageMap data r₀ le_rfl).f pq ≫
        (Y.spectralSequenceFirstPageXIso data pq i₁ i₂ hi₁ hi₂ n hn).hom =
      (X.spectralSequenceFirstPageXIso data pq i₁ i₂ hi₁ hi₂ n hn).hom ≫
        (φ.hom n).app (mk₁ (homOfLE (data.le₁₂' pq hi₁ hi₂))) := by
  subst i₁ i₂ n
  simpa only [Hom.spectralSequencePageMap, Hom.pageMap, Hom.pageMapComponent,
    spectralSequenceFirstPageXIso, spectralSequencePageXIso,
    SpectralObject.SpectralSequence.pageXIso, data.hi₀₁ pq, ← data.hi₂₃ pq,
    Iso.trans_hom, eqToIso_refl, Iso.refl_hom, Category.id_comp, Category.comp_id] using
      EMap_EIsoH φ (homOfLE (data.le₁₂ pq)) (data.deg pq)

end CategoryTheory.Abelian.SpectralObject
