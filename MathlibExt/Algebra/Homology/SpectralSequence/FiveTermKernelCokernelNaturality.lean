/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ShortComplex.ZeroDifferentialEndpointNaturality
public import MathlibExt.Algebra.Homology.ShortComplex.ChosenDegreeHomologyNaturality
public import MathlibExt.Algebra.Homology.SpectralSequence.FiveTermInfinityNaturality
public import MathlibExt.Algebra.Homology.SpectralSequence.NativeFiveTermTransgressionNaturality

/-!
# Naturality of the five-term kernel and cokernel comparisons

The third-page and infinity comparisons at \((0,1)\) and \((2,0)\)
commute with the same spectral-sequence map. Their target maps are the
kernel and cokernel maps of the original second-page differential.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.SpectralSequence

universe u v

variable {C : Type u} [Category.{v} C] [Abelian C]
  {E F : SpectralSequence C integerCohomologicalShape 2}

private theorem successorInverseSquare (φ : E ⟶ F) (pq : ℤ × ℤ) :
    (φ.hom 3 (by decide)).f pq ≫ (F.iso 2 3 pq (by decide) (by decide)).inv =
      (E.iso 2 3 pq (by decide) (by decide)).inv ≫
        HomologicalComplex.homologyMap (φ.hom 2 (by decide)) pq := by
  have h := φ.comm 2 3 pq (by decide) (by decide)
  have ht := congrArg
    (fun f => (E.iso 2 3 pq (by decide) (by decide)).inv ≫ f ≫
      (F.iso 2 3 pq (by decide) (by decide)).inv) h
  simpa only [Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id,
    Category.comp_id] using ht.symm

/-- **Third-page kernel coefficient square.** First-quadrant support
kills the incoming differential at \((0,1)\). The existing third-page
chart then intertwines the page map with the original \(d_2\) kernel map.

Source: derived here. -/
@[reassoc]
theorem nativeFiveTermPageThreeKernelIso_naturality
    (φ : E ⟶ F)
    (hNegE : ∀ pq : ℤ × ℤ, pq.1 < 0 → IsZero ((E.page 2 (by decide)).X pq))
    (hNegF : ∀ pq : ℤ × ℤ, pq.1 < 0 → IsZero ((F.page 2 (by decide)).X pq)) :
    (φ.hom 3 (by decide)).f (0, 1) ≫
        (F.nativeFiveTermPageThreeKernelIso hNegF).hom =
      (E.nativeFiveTermPageThreeKernelIso hNegE).hom ≫
        φ.nativeFiveTermTransgressionKernelMap := by
  let P := E.page 2 (by decide)
  let Q := F.page 2 (by decide)
  have hi : (integerCohomologicalShape 2).Rel (-2, 2) (0, 1) := by decide
  have hj : (integerCohomologicalShape 2).Rel (0, 1) (2, 0) := by decide
  have hPE := (hNegE (-2, 2) (by decide)).eq_zero_of_src (P.d (-2, 2) (0, 1))
  have hQF := (hNegF (-2, 2) (by decide)).eq_zero_of_src (Q.d (-2, 2) (0, 1))
  let aP := (P.homologyIsoSc' (-2, 2) (0, 1) (2, 0)
    ((integerCohomologicalShape 2).prev_eq' hi)
    ((integerCohomologicalShape 2).next_eq' hj)).hom
  let aQ := (Q.homologyIsoSc' (-2, 2) (0, 1) (2, 0)
    ((integerCohomologicalShape 2).prev_eq' hi)
    ((integerCohomologicalShape 2).next_eq' hj)).hom
  let bP := ((P.sc' (-2, 2) (0, 1) (2, 0)).homologyKernelIsoOfLeftZero hPE).hom
  let bQ := ((Q.sc' (-2, 2) (0, 1) (2, 0)).homologyKernelIsoOfLeftZero hQF).hom
  let ψ := (HomologicalComplex.shortComplexFunctor' C (integerCohomologicalShape 2)
    (-2, 2) (0, 1) (2, 0)).map (φ.hom 2 (by decide))
  have h₀ := successorInverseSquare φ (0, 1)
  have h₁ := HomologicalComplex.homologyIsoSc'_naturality (φ.hom 2 (by decide))
    (-2, 2) (0, 1) (2, 0) ((integerCohomologicalShape 2).prev_eq' hi)
    ((integerCohomologicalShape 2).next_eq' hj)
  have h₂ := ShortComplex.homologyKernelIsoOfLeftZero_naturality ψ hPE hQF
  change (φ.hom 3 (by decide)).f (0, 1) ≫
      ((F.iso 2 3 (0, 1) (by decide) (by decide)).inv ≫ aQ ≫ bQ) =
    ((E.iso 2 3 (0, 1) (by decide) (by decide)).inv ≫ aP ≫ bP) ≫
      φ.nativeFiveTermTransgressionKernelMap
  calc
    _ = ((φ.hom 3 (by decide)).f (0, 1) ≫
        (F.iso 2 3 (0, 1) (by decide) (by decide)).inv) ≫ aQ ≫ bQ := by
      simp only [Category.assoc]
    _ = ((E.iso 2 3 (0, 1) (by decide) (by decide)).inv ≫
        HomologicalComplex.homologyMap (φ.hom 2 (by decide)) (0, 1)) ≫ aQ ≫ bQ := by rw [h₀]
    _ = (E.iso 2 3 (0, 1) (by decide) (by decide)).inv ≫
        (HomologicalComplex.homologyMap (φ.hom 2 (by decide)) (0, 1) ≫ aQ) ≫ bQ := by
      simp only [Category.assoc]
    _ = (E.iso 2 3 (0, 1) (by decide) (by decide)).inv ≫
        (aP ≫ ShortComplex.homologyMap ψ) ≫ bQ := by rw [h₁]
    _ = (E.iso 2 3 (0, 1) (by decide) (by decide)).inv ≫ aP ≫
        (ShortComplex.homologyMap ψ ≫ bQ) := by simp only [Category.assoc]
    _ = (E.iso 2 3 (0, 1) (by decide) (by decide)).inv ≫ aP ≫
        (bP ≫ φ.nativeFiveTermTransgressionKernelMap) := by
      rw [h₂]
    _ = _ := by simp only [Category.assoc]

/-- **Third-page cokernel coefficient square.** First-quadrant support
kills the outgoing differential at \((2,0)\). The existing third-page
chart carries the same page map to the original \(d_2\) cokernel map.

Source: derived here. -/
@[reassoc]
theorem nativeFiveTermPageThreeCokernelIso_naturality
    (φ : E ⟶ F)
    (hLowE : ∀ pq : ℤ × ℤ, pq.2 < 0 → IsZero ((E.page 2 (by decide)).X pq))
    (hLowF : ∀ pq : ℤ × ℤ, pq.2 < 0 → IsZero ((F.page 2 (by decide)).X pq)) :
    (φ.hom 3 (by decide)).f (2, 0) ≫
        (F.nativeFiveTermPageThreeCokernelIso hLowF).hom =
      (E.nativeFiveTermPageThreeCokernelIso hLowE).hom ≫
        φ.nativeFiveTermTransgressionCokernelMap := by
  let P := E.page 2 (by decide)
  let Q := F.page 2 (by decide)
  have hi : (integerCohomologicalShape 2).Rel (0, 1) (2, 0) := by decide
  have hj : (integerCohomologicalShape 2).Rel (2, 0) (4, -1) := by decide
  have hPE := (hLowE (4, -1) (by decide)).eq_zero_of_tgt (P.d (2, 0) (4, -1))
  have hQF := (hLowF (4, -1) (by decide)).eq_zero_of_tgt (Q.d (2, 0) (4, -1))
  let aP := (P.homologyIsoSc' (0, 1) (2, 0) (4, -1)
    ((integerCohomologicalShape 2).prev_eq' hi)
    ((integerCohomologicalShape 2).next_eq' hj)).hom
  let aQ := (Q.homologyIsoSc' (0, 1) (2, 0) (4, -1)
    ((integerCohomologicalShape 2).prev_eq' hi)
    ((integerCohomologicalShape 2).next_eq' hj)).hom
  let bP := ((P.sc' (0, 1) (2, 0) (4, -1)).homologyCokernelIsoOfRightZero hPE).hom
  let bQ := ((Q.sc' (0, 1) (2, 0) (4, -1)).homologyCokernelIsoOfRightZero hQF).hom
  let ψ := (HomologicalComplex.shortComplexFunctor' C (integerCohomologicalShape 2)
    (0, 1) (2, 0) (4, -1)).map (φ.hom 2 (by decide))
  have h₀ := successorInverseSquare φ (2, 0)
  have h₁ := HomologicalComplex.homologyIsoSc'_naturality (φ.hom 2 (by decide))
    (0, 1) (2, 0) (4, -1) ((integerCohomologicalShape 2).prev_eq' hi)
    ((integerCohomologicalShape 2).next_eq' hj)
  have h₂ := ShortComplex.homologyCokernelIsoOfRightZero_naturality ψ hPE hQF
  change (φ.hom 3 (by decide)).f (2, 0) ≫
      ((F.iso 2 3 (2, 0) (by decide) (by decide)).inv ≫ aQ ≫ bQ) =
    ((E.iso 2 3 (2, 0) (by decide) (by decide)).inv ≫ aP ≫ bP) ≫
      φ.nativeFiveTermTransgressionCokernelMap
  calc
    _ = ((φ.hom 3 (by decide)).f (2, 0) ≫
        (F.iso 2 3 (2, 0) (by decide) (by decide)).inv) ≫ aQ ≫ bQ := by
      simp only [Category.assoc]
    _ = ((E.iso 2 3 (2, 0) (by decide) (by decide)).inv ≫
        HomologicalComplex.homologyMap (φ.hom 2 (by decide)) (2, 0)) ≫ aQ ≫ bQ := by rw [h₀]
    _ = (E.iso 2 3 (2, 0) (by decide) (by decide)).inv ≫
        (HomologicalComplex.homologyMap (φ.hom 2 (by decide)) (2, 0) ≫ aQ) ≫ bQ := by
      simp only [Category.assoc]
    _ = (E.iso 2 3 (2, 0) (by decide) (by decide)).inv ≫
        (aP ≫ ShortComplex.homologyMap ψ) ≫ bQ := by rw [h₁]
    _ = (E.iso 2 3 (2, 0) (by decide) (by decide)).inv ≫ aP ≫
        (ShortComplex.homologyMap ψ ≫ bQ) := by simp only [Category.assoc]
    _ = (E.iso 2 3 (2, 0) (by decide) (by decide)).inv ≫ aP ≫
        (bP ≫ φ.nativeFiveTermTransgressionCokernelMap) := by
      rw [h₂]
    _ = _ := by simp only [Category.assoc]

section Infinity

variable [LocallySmall.{v} C] [WellPowered.{v} C]
  [HasWidePullbacks.{v} C] [HasCoproducts.{v} C]

/-- **Infinity kernel coefficient square.** The genuine infinity map
at \((0,1)\) commutes with the composite third-page kernel comparison
under the actual first-quadrant support conditions.

Source: derived here. -/
@[reassoc]
theorem nativeFiveTermInfinityKernelIso_naturality
    (φ : E ⟶ F)
    (hNegE : ∀ pq : ℤ × ℤ, pq.1 < 0 → IsZero ((E.page 2 (by decide)).X pq))
    (hLowE : ∀ pq : ℤ × ℤ, pq.2 < 0 → IsZero ((E.page 2 (by decide)).X pq))
    (hNegF : ∀ pq : ℤ × ℤ, pq.1 < 0 → IsZero ((F.page 2 (by decide)).X pq))
    (hLowF : ∀ pq : ℤ × ℤ, pq.2 < 0 → IsZero ((F.page 2 (by decide)).X pq)) :
    nativeInfinityMap φ (0, 1) ≫ (F.nativeFiveTermInfinityKernelIso hNegF hLowF).hom =
      (E.nativeFiveTermInfinityKernelIso hNegE hLowE).hom ≫
        φ.nativeFiveTermTransgressionKernelMap := by
  have h₀ := nativeFiveTermInfinityPageThreeIso_naturality φ
    hNegE hLowE hNegF hLowF (0, 1) (by decide) (by decide)
  have h₁ := nativeFiveTermPageThreeKernelIso_naturality φ hNegE hNegF
  change nativeInfinityMap φ (0, 1) ≫
      ((F.nativeFiveTermInfinityPageThreeIso hNegF hLowF (0, 1)
        (by decide) (by decide)).hom ≫ (F.nativeFiveTermPageThreeKernelIso hNegF).hom) =
    ((E.nativeFiveTermInfinityPageThreeIso hNegE hLowE (0, 1)
      (by decide) (by decide)).hom ≫ (E.nativeFiveTermPageThreeKernelIso hNegE).hom) ≫
      φ.nativeFiveTermTransgressionKernelMap
  calc
    _ = (nativeInfinityMap φ (0, 1) ≫
        (F.nativeFiveTermInfinityPageThreeIso hNegF hLowF (0, 1)
          (by decide) (by decide)).hom) ≫
        (F.nativeFiveTermPageThreeKernelIso hNegF).hom := by simp only [Category.assoc]
    _ = ((E.nativeFiveTermInfinityPageThreeIso hNegE hLowE (0, 1)
        (by decide) (by decide)).hom ≫ (φ.hom 3 (by decide)).f (0, 1)) ≫
        (F.nativeFiveTermPageThreeKernelIso hNegF).hom := by rw [h₀]
    _ = (E.nativeFiveTermInfinityPageThreeIso hNegE hLowE (0, 1)
        (by decide) (by decide)).hom ≫
        ((φ.hom 3 (by decide)).f (0, 1) ≫
          (F.nativeFiveTermPageThreeKernelIso hNegF).hom) := by simp only [Category.assoc]
    _ = _ := by rw [h₁]; simp only [Category.assoc]

/-- **Infinity cokernel coefficient square.** The genuine infinity
map at \((2,0)\) carries the third-page cokernel comparison to the
induced cokernel map of the same second-page differential.

Source: derived here. -/
@[reassoc]
theorem nativeFiveTermInfinityCokernelIso_naturality
    (φ : E ⟶ F)
    (hNegE : ∀ pq : ℤ × ℤ, pq.1 < 0 → IsZero ((E.page 2 (by decide)).X pq))
    (hLowE : ∀ pq : ℤ × ℤ, pq.2 < 0 → IsZero ((E.page 2 (by decide)).X pq))
    (hNegF : ∀ pq : ℤ × ℤ, pq.1 < 0 → IsZero ((F.page 2 (by decide)).X pq))
    (hLowF : ∀ pq : ℤ × ℤ, pq.2 < 0 → IsZero ((F.page 2 (by decide)).X pq)) :
    nativeInfinityMap φ (2, 0) ≫ (F.nativeFiveTermInfinityCokernelIso hNegF hLowF).hom =
      (E.nativeFiveTermInfinityCokernelIso hNegE hLowE).hom ≫
        φ.nativeFiveTermTransgressionCokernelMap := by
  have h₀ := nativeFiveTermInfinityPageThreeIso_naturality φ
    hNegE hLowE hNegF hLowF (2, 0) (by decide) (by decide)
  have h₁ := nativeFiveTermPageThreeCokernelIso_naturality φ hLowE hLowF
  change nativeInfinityMap φ (2, 0) ≫
      ((F.nativeFiveTermInfinityPageThreeIso hNegF hLowF (2, 0)
        (by decide) (by decide)).hom ≫ (F.nativeFiveTermPageThreeCokernelIso hLowF).hom) =
    ((E.nativeFiveTermInfinityPageThreeIso hNegE hLowE (2, 0)
      (by decide) (by decide)).hom ≫ (E.nativeFiveTermPageThreeCokernelIso hLowE).hom) ≫
      φ.nativeFiveTermTransgressionCokernelMap
  calc
    _ = (nativeInfinityMap φ (2, 0) ≫
        (F.nativeFiveTermInfinityPageThreeIso hNegF hLowF (2, 0)
          (by decide) (by decide)).hom) ≫
        (F.nativeFiveTermPageThreeCokernelIso hLowF).hom := by simp only [Category.assoc]
    _ = ((E.nativeFiveTermInfinityPageThreeIso hNegE hLowE (2, 0)
        (by decide) (by decide)).hom ≫ (φ.hom 3 (by decide)).f (2, 0)) ≫
        (F.nativeFiveTermPageThreeCokernelIso hLowF).hom := by rw [h₀]
    _ = (E.nativeFiveTermInfinityPageThreeIso hNegE hLowE (2, 0)
        (by decide) (by decide)).hom ≫
        ((φ.hom 3 (by decide)).f (2, 0) ≫
          (F.nativeFiveTermPageThreeCokernelIso hLowF).hom) := by simp only [Category.assoc]
    _ = _ := by rw [h₁]; simp only [Category.assoc]

end Infinity

end CategoryTheory.SpectralSequence
