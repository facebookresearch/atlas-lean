/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.PartialTotalSecondPageNaturality
public import MathlibExt.Algebra.Homology.PartialTotalCanonicalGradedNaturality

/-!
# Naturality of the actual finite stable-page coordinates

The sufficiently late partial-total page is compared with the canonical
bottom-to-top spectral term by the original native interval maps. A
bicomplex map commutes with these same maps. The inverse lower comparison
is handled by its existing isomorphism equation, without a new vanishing
or stabilization hypothesis.

The resulting square with the actual cokernel graded piece retains the
original bounds `p + 1 ≤ r` and `q + 2 ≤ r`, the same page map and the same
homology-filtration graded map.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.ComposableArrows

universe v u

namespace HomologicalComplex₂

variable {C : Type u} [Category.{v} C] [Abelian C]
  {K L : HomologicalComplex₂ C (ComplexShape.down ℕ) (ComplexShape.down ℕ)}

local notation "core" => CategoryTheory.Abelian.SpectralObject.coreE₁IncreasingHomologicalNat

set_option backward.isDefEq.respectTransparency false in
unseal CategoryTheory.Abelian.SpectralObject.spectralSequence in
/-- The actual late-page comparison preserves the original canonical-term
`EMap`. Its interval maps are the native lower inverse and upper map. -/
@[reassoc]
theorem partialTotalStablePageCanonicalGradedTermIso_hom_naturality
    (φ : K ⟶ L) (r : ℤ) (hr : 1 ≤ r) (p q : ℕ)
    (hlower : (p : ℤ) + 1 ≤ r) (hupper : (q : ℤ) + 2 ≤ r) :
    ((partialTotalSpectralSequenceMap φ).hom r hr).f (p, q) ≫
        (L.partialTotalStablePageCanonicalGradedTermIso r hr p q hlower hupper).hom =
      (K.partialTotalStablePageCanonicalGradedTermIso r hr p q hlower hupper).hom ≫
        partialTotalCanonicalGradedTermMap φ (p + q) p := by
  let X := K.partialTotalSpectralObject
  let Y := L.partialTotalSpectralObject
  let Ω := horizontalCompleteFiltrationSpectralObjectMap φ
  let l₀ : EInt := ((p : ℤ) - r : ℤ)
  let l₁ := partialTotalHomologyPreviousIndex p
  let l₂ : EInt := (p : ℤ)
  let l₃ : EInt := ((p : ℤ) + r - 1 : ℤ)
  have h₀₁ : l₀ ≤ l₁ := by
    dsimp only [l₀, l₁]
    rw [partialTotalHomologyPreviousIndex_eq_sub]
    exact WithBotTop.coe_monotone (by omega)
  have h₁₂ : l₁ ≤ l₂ := partialTotalHomologyPreviousIndex_le p
  have h₂₃ : l₂ ≤ l₃ := WithBotTop.coe_monotone (by dsimp [l₂, l₃]; omega)
  let n₀ : ℤ := -((p + q + 1 : ℕ) : ℤ)
  let n₁ : ℤ := -((p + q : ℕ) : ℤ)
  let n₂ : ℤ := -((p + q : ℕ) : ℤ) + 1
  have hdeg : n₁ = core.deg (p, q) := by
    change -((p + q : ℕ) : ℤ) = -(p : ℤ) - (q : ℤ)
    omega
  let eK := X.spectralSequencePageXIso core r hr (p, q) l₀ l₁ l₂ l₃
    rfl (partialTotalHomologyPreviousIndex_eq_sub p) rfl rfl n₀ n₁ n₂ hdeg
    (by dsimp [n₀, n₁]; omega) rfl
  let eL := Y.spectralSequencePageXIso core r hr (p, q) l₀ l₁ l₂ l₃
    rfl (partialTotalHomologyPreviousIndex_eq_sub p) rfl rfl n₀ n₁ n₂ hdeg
    (by dsimp [n₀, n₁]; omega) rfl
  have hPage : ((partialTotalSpectralSequenceMap φ).hom r hr).f (p, q) ≫ eL.hom =
      eK.hom ≫ CategoryTheory.Abelian.SpectralObject.Hom.EMap Ω
        (homOfLE h₀₁) (homOfLE h₁₂) (homOfLE h₂₃) n₀ n₁ n₂ := by
    simpa only [eK, eL, partialTotalSpectralSequenceMap,
      CategoryTheory.Abelian.SpectralObject.Hom.spectralSequenceMap_hom,
      CategoryTheory.Abelian.SpectralObject.Hom.spectralSequencePageMap,
      CategoryTheory.Abelian.SpectralObject.Hom.pageMap,
      CategoryTheory.Abelian.SpectralObject.spectralSequencePageXIso] using
      CategoryTheory.Abelian.SpectralObject.Hom.pageMapComponent_pageXIso_hom Ω core r hr
        (p, q) l₀ l₁ l₂ l₃ rfl (partialTotalHomologyPreviousIndex_eq_sub p) rfl rfl
        n₀ n₁ n₂ hdeg (by dsimp [n₀, n₁]; omega) rfl
  have hLower :
      X.mapFourδ₁Toδ₀' ⊥ l₀ l₁ l₂ l₃ bot_le h₀₁ h₁₂ h₂₃ n₀ n₁ n₂ ≫
        CategoryTheory.Abelian.SpectralObject.Hom.EMap Ω
          (homOfLE h₀₁) (homOfLE h₁₂) (homOfLE h₂₃) n₀ n₁ n₂ =
      CategoryTheory.Abelian.SpectralObject.Hom.EMap Ω
          (homOfLE (show (⊥ : EInt) ≤ l₁ from bot_le))
          (homOfLE h₁₂) (homOfLE h₂₃) n₀ n₁ n₂ ≫
        Y.mapFourδ₁Toδ₀' ⊥ l₀ l₁ l₂ l₃ bot_le h₀₁ h₁₂ h₂₃ n₀ n₁ n₂ :=
    CategoryTheory.Abelian.SpectralObject.Hom.map_EMap Ω
      (homOfLE (show (⊥ : EInt) ≤ l₁ from bot_le)) (homOfLE h₁₂) (homOfLE h₂₃)
      (homOfLE h₀₁) (homOfLE h₁₂) (homOfLE h₂₃)
      (fourδ₁Toδ₀' ⊥ l₀ l₁ l₂ l₃ bot_le h₀₁ h₁₂ h₂₃) n₀ n₁ n₂
  have hUpper :
      X.mapFourδ₄Toδ₃' ⊥ l₁ l₂ l₃ ⊤ bot_le h₁₂ h₂₃ le_top n₀ n₁ n₂ ≫
        partialTotalCanonicalGradedTermMap φ (p + q) p =
      CategoryTheory.Abelian.SpectralObject.Hom.EMap Ω
          (homOfLE (show (⊥ : EInt) ≤ l₁ from bot_le))
          (homOfLE h₁₂) (homOfLE h₂₃) n₀ n₁ n₂ ≫
        Y.mapFourδ₄Toδ₃' ⊥ l₁ l₂ l₃ ⊤ bot_le h₁₂ h₂₃ le_top n₀ n₁ n₂ :=
    CategoryTheory.Abelian.SpectralObject.Hom.map_EMap Ω
      (homOfLE (show (⊥ : EInt) ≤ l₁ from bot_le)) (homOfLE h₁₂) (homOfLE h₂₃)
      (homOfLE (show (⊥ : EInt) ≤ l₁ from bot_le)) (homOfLE h₁₂)
      (homOfLE (show l₂ ≤ (⊤ : EInt) from le_top))
      (fourδ₄Toδ₃' ⊥ l₁ l₂ l₃ ⊤ bot_le h₁₂ h₂₃ le_top) n₀ n₁ n₂
  simp only [partialTotalStablePageCanonicalGradedTermIso, Iso.trans_hom, Iso.symm_hom]
  rw [reassoc_of% hPage]
  apply (cancel_epi eK.hom).2
  rw [eq_comm, Iso.inv_comp_eq, ← Category.assoc, hLower]
  simpa only [Category.assoc, Iso.hom_inv_id_assoc] using hUpper

/-- The actual stable-page comparison to the actual cokernel homology graded
piece is natural under a bicomplex map, with exactly the original two bounds. -/
@[reassoc]
theorem partialTotalStablePageHomologyGradedIso_hom_naturality
    (φ : K ⟶ L) (r : ℤ) (hr : 1 ≤ r) (p q : ℕ)
    (hlower : (p : ℤ) + 1 ≤ r) (hupper : (q : ℤ) + 2 ≤ r) :
    ((partialTotalSpectralSequenceMap φ).hom r hr).f (p, q) ≫
        (L.partialTotalStablePageHomologyGradedIso r hr p q hlower hupper).hom =
      (K.partialTotalStablePageHomologyGradedIso r hr p q hlower hupper).hom ≫
        partialTotalHomologyGradedMap φ (p + q) p := by
  have hPage := partialTotalStablePageCanonicalGradedTermIso_hom_naturality
    φ r hr p q hlower hupper
  have hGraded := partialTotalCanonicalGradedTermIso_hom_naturality φ (p + q) p
  calc
    _ = (K.partialTotalStablePageCanonicalGradedTermIso r hr p q hlower hupper).hom ≫
        partialTotalCanonicalGradedTermMap φ (p + q) p ≫
        (L.partialTotalCanonicalGradedTermIso (p + q) p).hom := by
      simpa only [partialTotalStablePageHomologyGradedIso, Iso.trans_hom, Category.assoc] using
        hPage =≫ (L.partialTotalCanonicalGradedTermIso (p + q) p).hom
    _ = _ := by
      simpa only [partialTotalStablePageHomologyGradedIso, Iso.trans_hom, Category.assoc] using
        (K.partialTotalStablePageCanonicalGradedTermIso r hr p q hlower hupper).hom ≫= hGraded

end HomologicalComplex₂
