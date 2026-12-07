/-
Copyright (c) 2026 Toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Toskua
-/

module

public import MathlibExt.Algebra.Homology.DerivedCategory.BoundedModelQuasiIsoCoefficientTransport

/-!
# Coefficient compatibility of stable and limiting hypercohomology pages

The coefficient spectral-object map induces the map of every finite page and
the map of its inverse page tower. At a page beyond the omitted-interval
bounds, the finite-page map agrees with the map on the restriction-kernel
graded piece. This is proved using the page's interval presentation and the
existing interval-kernel graded comparison.

The limiting map is the limit of those same page maps. Its convergence chart
therefore agrees with the same coefficient graded map. Together with the
input naturality of the graded maps, this gives the coefficient square for
both directions of a bounded-model isomorphism on the limiting page.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uC vC wC uD vD wD

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open CategoryTheory.Abelian.SpectralObject SpectralSequenceDataCore

namespace CategoryTheory.NatTrans

variable {C : Type uC} [Category.{vC} C] [Abelian C] [EnoughInjectives C]
  [HasDerivedCategory.{wC} C]
  {D : Type uD} [Category.{vD} D] [Abelian D] [HasDerivedCategory.{wD} D]
  {F G : C ⥤ D} [F.Additive] [G.Additive] (τ : F ⟶ G)

unseal CategoryTheory.Abelian.SpectralObject.spectralSequence in
/-- The coefficient map of a stable finite page is the actual coefficient graded map. -/
@[reassoc]
theorem boundedModelCoefficientPageMap_graded
    (K : DerivedCategory.Plus C) (b : ℤ) [K.IsGE b]
    (r : ℤ) (hr : 2 ≤ r) (p q : ℤ)
    (hleft : q - r + 2 ≤ b) (hright : p < r) :
    (τ.boundedModelCoefficientPageMap K r hr).f (p, q) ≫
        (G.rightDerivedFunctorPlusPageGradedIso K b r hr p q hleft hright).hom =
      (F.rightDerivedFunctorPlusPageGradedIso K b r hr p q hleft hright).hom ≫
        τ.boundedModelCoefficientGradedMap K (p + q) p := by
  let Y := F.rightDerivedFunctorPlusSpectralObject K
  let Z := G.rightDerivedFunctorPlusSpectralObject K
  let φ := τ.boundedModelCoefficientSpectralObjects.app K
  let h₀₁ : ((q - r + 2 : ℤ) : EInt) ≤ (q : EInt) := by simp; omega
  let h₁₂ : (q : EInt) ≤ ((q + 1 : ℤ) : EInt) := by simp
  let h₂₃ : ((q + 1 : ℤ) : EInt) ≤ ((q + r - 1 : ℤ) : EInt) := by simp; omega
  let eY := F.rightDerivedFunctorPlusPageIntervalIso K r hr p q
  let eZ := G.rightDerivedFunctorPlusPageIntervalIso K r hr p q
  let gY := Y.finiteIntervalKernelGradedIso (p + q) h₀₁ h₁₂ h₂₃
    (F.isZero_rightDerivedFunctorPlus_lowerInterval K b (p + q + 1) (q - r + 2) hleft)
    (F.isZero_rightDerivedFunctorPlus_upperInterval K (p + q - 1) (q + r - 1) (by omega))
  let gZ := Z.finiteIntervalKernelGradedIso (p + q) h₀₁ h₁₂ h₂₃
    (G.isZero_rightDerivedFunctorPlus_lowerInterval K b (p + q + 1) (q - r + 2) hleft)
    (G.isZero_rightDerivedFunctorPlus_upperInterval K (p + q - 1) (q + r - 1) (by omega))
  let eMap := φ.EMap (homOfLE h₀₁) (homOfLE h₁₂) (homOfLE h₂₃)
    (p + q - 1) (p + q) (p + q + 1) (by omega) (by omega)
  have hpage : (τ.boundedModelCoefficientPageMap K r hr).f (p, q) ≫ eZ.hom =
      eY.hom ≫ eMap := by
    simpa [eY, eZ, eMap, φ, boundedModelCoefficientPageMap_eq,
      Functor.rightDerivedFunctorPlusPageIntervalIso,
      CategoryTheory.Abelian.SpectralObject.SpectralSequence.pageXIso,
      Hom.spectralSequencePageMap, Hom.pageMap] using
      φ.pageMapComponent_pageXIso_hom coreE₂Cohomological r hr (p, q)
        ((q - r + 2 : ℤ) : EInt) (q : EInt) ((q + 1 : ℤ) : EInt)
        ((q + r - 1 : ℤ) : EInt) rfl rfl rfl rfl
        (p + q - 1) (p + q) (p + q + 1) rfl (by omega) (by omega)
  have hgraded : eMap ≫ gZ.hom = gY.hom ≫
      φ.stableIntervalKernelGradedMap (p + q) h₁₂ :=
    φ.finiteIntervalKernelGradedIso_naturality (p + q) h₀₁ h₁₂ h₂₃ _ _ _ _
  have hraw : (τ.boundedModelCoefficientPageMap K r hr).f (p, q) ≫ (eZ ≪≫ gZ).hom =
      (eY ≪≫ gY).hom ≫ φ.stableIntervalKernelGradedMap (p + q) h₁₂ := by
    simp only [Iso.trans_hom]
    rw [← Category.assoc, hpage, Category.assoc, hgraded, ← Category.assoc]
  have hcut : p + q - p + 1 = q + 1 := by omega
  have hcut' : p + q - (p + 1) + 1 = q := by omega
  simpa [Functor.rightDerivedFunctorPlusPageGradedIso, boundedModelCoefficientGradedMap,
    Functor.rightDerivedFunctorPlusGraded, Functor.rightDerivedFunctorPlusFiltration,
    stableIntervalKernelGraded, eY, eZ, gY, gZ, Y, Z, φ, hcut, hcut', Category.assoc]
      using hraw

/-- The coefficient infinity map is the limit of the same coefficient page-tower map. -/
def boundedModelCoefficientInfinityMap
    (K : DerivedCategory.Plus C) (b : ℤ) [K.IsGE b] (p q : ℤ) :
    F.rightDerivedFunctorPlusPageInfinity K b p q ⟶
      G.rightDerivedFunctorPlusPageInfinity K b p q := by
  letI := F.rightDerivedFunctorPlusPageTower_hasLimit K b p q
  letI := G.rightDerivedFunctorPlusPageTower_hasLimit K b p q
  exact (F.rightDerivedFunctorPlusSpectralSequence K).inversePageInfinityMap
    (τ.boundedModelCoefficientSpectralSequences.app K)
    (Functor.rightDerivedFunctorPlusPageTowerStart p) (le_max_left _ _) (p, q)
    (F.rightDerivedFunctorPlusPageTower_incoming K p q)
    (G.rightDerivedFunctorPlusPageTower_incoming K p q)

/-- The actual limiting coefficient map agrees with the actual coefficient graded map. -/
@[reassoc]
theorem boundedModelCoefficientInfinityMap_graded
    (K : DerivedCategory.Plus C) (b : ℤ) [K.IsGE b] (p q : ℤ) :
    τ.boundedModelCoefficientInfinityMap K b p q ≫
        (G.rightDerivedFunctorPlusPageInfinityGradedIso K b p q).hom =
      (F.rightDerivedFunctorPlusPageInfinityGradedIso K b p q).hom ≫
        τ.boundedModelCoefficientGradedMap K (p + q) p := by
  let a := Functor.rightDerivedFunctorPlusPageTowerStart p
  let N := Functor.rightDerivedFunctorPlusPageTowerStableOffset b p q
  have ha : 2 ≤ a := le_max_left _ _
  have hp : p + 1 ≤ a := le_max_right _ _
  have hR : q - b + 2 ≤ a + N := by
    dsimp [a, N, Functor.rightDerivedFunctorPlusPageTowerStableOffset]
    omega
  letI := F.rightDerivedFunctorPlusPageTower_hasLimit K b p q
  letI := G.rightDerivedFunctorPlusPageTower_hasLimit K b p q
  have hlimit := (F.rightDerivedFunctorPlusSpectralSequence K).inversePageInfinityIsoAt_naturality
    (τ.boundedModelCoefficientSpectralSequences.app K) a ha (p, q)
    (F.rightDerivedFunctorPlusPageTower_incoming K p q)
    (G.rightDerivedFunctorPlusPageTower_incoming K p q) N
    (fun k hk => F.rightDerivedFunctorPlusPageTower_outgoing K b p q k hk)
    (fun k hk => G.rightDerivedFunctorPlusPageTower_outgoing K b p q k hk)
  have hpage := τ.boundedModelCoefficientPageMap_graded K b (a + N) (by omega)
    p q (by omega) (by omega)
  dsimp only [boundedModelCoefficientInfinityMap, Functor.rightDerivedFunctorPlusPageInfinityGradedIso]
  simp only [Iso.trans_hom, Category.assoc]
  rw [← Category.assoc, hlimit, Category.assoc, hpage, ← Category.assoc]

/-- Input maps and coefficient maps commute on the limiting page with the specified true bound. -/
@[reassoc]
theorem boundedModelCoefficientInfinityMap_naturality
    {K L : DerivedCategory.Plus C} (f : K ⟶ L)
    (b : ℤ) [K.IsGE b] [L.IsGE b] (p q : ℤ) :
    F.rightDerivedFunctorPlusPageInfinityMap f b p q ≫
        τ.boundedModelCoefficientInfinityMap L b p q =
      τ.boundedModelCoefficientInfinityMap K b p q ≫
        G.rightDerivedFunctorPlusPageInfinityMap f b p q := by
  apply (cancel_mono (G.rightDerivedFunctorPlusPageInfinityGradedIso L b p q).hom).1
  rw [Category.assoc, τ.boundedModelCoefficientInfinityMap_graded,
    ← Category.assoc, F.rightDerivedFunctorPlusPageInfinityGradedIso_naturality,
    Category.assoc, τ.boundedModelCoefficientGradedMap_naturality,
    ← Category.assoc, ← τ.boundedModelCoefficientInfinityMap_graded,
    Category.assoc, ← G.rightDerivedFunctorPlusPageInfinityGradedIso_naturality]

/-- Both directions of the bounded-model infinity isomorphism commute with coefficients. -/
theorem boundedModelCoefficientInfinityIso_squares
    {K L : DerivedCategory.Plus C} (e : K ≅ L)
    (b : ℤ) [K.IsGE b] [L.IsGE b] (p q : ℤ) :
    ((F.boundedModelInfinityIso e b p q).hom ≫ τ.boundedModelCoefficientInfinityMap L b p q =
      τ.boundedModelCoefficientInfinityMap K b p q ≫ (G.boundedModelInfinityIso e b p q).hom) ∧
    ((F.boundedModelInfinityIso e b p q).inv ≫ τ.boundedModelCoefficientInfinityMap K b p q =
      τ.boundedModelCoefficientInfinityMap L b p q ≫ (G.boundedModelInfinityIso e b p q).inv) :=
  ⟨τ.boundedModelCoefficientInfinityMap_naturality e.hom b p q,
    τ.boundedModelCoefficientInfinityMap_naturality e.inv b p q⟩

end CategoryTheory.NatTrans
