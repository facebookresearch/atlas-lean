/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.PartialTotalSecondPageVerticalHomology
public import MathlibExt.Algebra.Homology.PartialTotalStageRowNaturality
public import MathlibExt.Algebra.Homology.SpectralObject.CokernelSequenceNaturality

/-!
# The actual stage class and the native second-page quotient

Map the original bottom-to-stage interval into the lower page-one cycle
window. The native spectral-object quotient then lands in the actual
page-one cycle object. Its native upper map is the page-two quotient.

The original stage map and the native cycle inclusion agree before the
page-two quotient. Native restriction and vertical-homology comparisons
give the corresponding ordinary cycle-class representative.
-/

@[expose] public noncomputable section

universe u v

open CategoryTheory CategoryTheory.Limits CategoryTheory.ComposableArrows

namespace HomologicalComplex₂

variable {C : Type u} [Category.{v} C] [Abelian C]
  (B : HomologicalComplex₂ C (.down ℕ) (.down ℕ))

local notation "X" => B.partialTotalSpectralObject
local notation "core" => CategoryTheory.Abelian.SpectralObject.coreE₁IncreasingHomologicalNat

namespace PartialTotalFirstPageChoice

variable (χ : PartialTotalFirstPageChoice B)

unseal CategoryTheory.Abelian.SpectralObject.spectralSequence in
/-- The original stage interval maps through the native lower window and its actual cycle quotient. -/
def stageToFirstPageCycles (p q : ℕ) :
    let η := χ.pageTransitionIndex p q
    ((X.H η.n₁).obj (mk₁ (homOfLE (bot_le : (⊥ : EInt) ≤ η.i₂)))) ⟶
      (χ.pageOneHomologyData p q).left.K := by
  let η := χ.pageTransitionIndex p q
  let h₀₂ : η.i₀' ≤ η.i₂ := η.hi₀'₁.trans η.hi₁₂
  change ((X.H η.n₁).obj (mk₁ (homOfLE (bot_le : (⊥ : EInt) ≤ η.i₂)))) ⟶
    X.E (homOfLE η.hi₀'₁) (homOfLE η.hi₁₂) (homOfLE η.hi₂₃)
      η.n₀ η.n₁ η.n₂ η.hn₁ η.hn₂
  exact (X.H η.n₁).map (twoδ₁Toδ₀
      (homOfLE (bot_le : (⊥ : EInt) ≤ η.i₀')) (homOfLE h₀₂)
      (homOfLE (bot_le : (⊥ : EInt) ≤ η.i₂)) (by subsingleton)) ≫
    (X.cokernelSequenceE (homOfLE η.hi₀'₁) (homOfLE η.hi₁₂) (homOfLE η.hi₂₃)
      (homOfLE h₀₂) (by subsingleton) η.n₀ η.n₁ η.n₂ η.hn₁ η.hn₂).g

/-- The actual second-page map is the native upper cycle quotient followed by its page coordinate. -/
def stageToSecondPage (p q : ℕ) :
    let η := χ.pageTransitionIndex p q
    ((X.H η.n₁).obj (mk₁ (homOfLE (bot_le : (⊥ : EInt) ≤ η.i₂)))) ⟶
      χ.pageTwo.X (p, q) :=
  χ.stageToFirstPageCycles p q ≫ (χ.pageOneHomologyData p q).left.π ≫
    (χ.pageTwoCoordinateIso p q).inv

/-- Its original page-two quotient is exactly the quotient from the package-owned native HomologyData. -/
@[reassoc]
lemma stageToSecondPage_comp_coordinate (p q : ℕ) :
    χ.stageToSecondPage p q ≫ (χ.pageTwoCoordinateIso p q).hom =
      χ.stageToFirstPageCycles p q ≫ (χ.pageOneHomologyData p q).left.π := by
  simp only [stageToSecondPage, Category.assoc, Iso.inv_hom_id, Category.comp_id]

unseal CategoryTheory.Abelian.SpectralObject.spectralSequence in
/-- The actual native cycle inclusion recovers the original stage-to-first-page map. -/
@[reassoc]
lemma stageToFirstPageCycles_comp_i (p q : ℕ) :
    χ.stageToFirstPageCycles p q ≫ (χ.pageOneHomologyData p q).left.i =
      B.partialTotalStageToFirstPage p q := by
  let η := χ.pageTransitionIndex p q
  rw [χ.pageOneHomologyData_left_i]
  apply (cancel_mono (X.spectralSequenceFirstPageXIso core (p, q)
    (core.i₁ (p, q)) (core.i₂ (p, q)) rfl rfl (core.deg (p, q)) rfl).hom).1
  dsimp only [stageToFirstPageCycles, partialTotalStageToFirstPage]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  change (X.H η.n₁).map (twoδ₁Toδ₀
      (homOfLE (bot_le : (⊥ : EInt) ≤ η.i₀'))
      (homOfLE (η.hi₀'₁.trans η.hi₁₂))
      (homOfLE (bot_le : (⊥ : EInt) ≤ η.i₂)) _) ≫
    (X.cokernelSequenceE (homOfLE η.hi₀'₁) (homOfLE η.hi₁₂) (𝟙 η.i₂)
      (homOfLE (η.hi₀'₁.trans η.hi₁₂)) _ η.n₀ η.n₁ η.n₂ η.hn₁ η.hn₂).g ≫
      X.mapFourδ₁Toδ₀' η.i₀' η.i₁ η.i₁ η.i₂ η.i₂
        η.hi₀'₁ le_rfl η.hi₁₂ le_rfl η.n₀ η.n₁ η.n₂ η.hn₁ η.hn₂ ≫
        (X.EIsoH (homOfLE η.hi₁₂) η.n₀ η.n₁ η.n₂ η.hn₁ η.hn₂).hom =
    (X.H η.n₁).map (B.partialTotalStageFirstPageArrow p q)
  rw [reassoc_of% (X.cokernelSequenceE_firstPage_projection η.hi₀'₁ η.hi₁₂
    η.n₀ η.n₁ η.n₂ η.hn₁ η.hn₂), ← Functor.map_comp]
  congr 1
  ext i
  fin_cases i <;> subsingleton

/-- The ordinary cycle-class representative of the same native second-page coordinate,
in every horizontal and vertical degree. -/
@[reassoc]
lemma secondPageVerticalHomologyIso_inv_cycles (p q : ℕ) :
    (B.verticalHomologyComplex q).homologyπ p ≫ (χ.secondPageVerticalHomologyIso p q).inv =
      HomologicalComplex.cyclesMap (χ.verticalHomologyIso q).inv p ≫
        (χ.rowRestriction q).homologyπ p ≫
        (χ.restrictionHomologyIso (χ.restrictionIndex p q)).hom ≫
        (χ.pageOneTwoIso p q).hom := by
  simp only [secondPageVerticalHomologyIso, Iso.trans_inv, Iso.symm_inv,
    HomologicalComplex.homologyMapIso_inv, Category.assoc]
  rw [HomologicalComplex.homologyπ_naturality_assoc]

end PartialTotalFirstPageChoice

end HomologicalComplex₂
