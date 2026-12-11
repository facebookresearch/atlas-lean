/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.CrossSectionalCtLikelihood
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum

/-! # Two-age tests for cross-sectional Ct likelihoods -/

open Epidemiology MeasureTheory Set
open scoped BigOperators

namespace DomainsTest.CrossSectionalCtLikelihood

noncomputable section

-- Normalizing the constant raw weight 2 on [0,1) gives density 1; detection differs by age.
private def assay : CtAssay 2 :=
  CtAssay.ofUnnormalized 1 (fun a => if a = 0 then ⟨1, by norm_num⟩ else ⟨1 / 2, by norm_num⟩)
    (fun _ _ => 2) (by intros; norm_num) (fun _ => integrableOn_const (by simp))
    (by intros; norm_num [setIntegral_const, Real.volume_real_Ico, smul_eq_mul])

private lemma density_eq_one (a : Fin 2) (x : ℝ) : assay.density a x = 1 := by
  norm_num [assay, CtAssay.ofUnnormalized, setIntegral_const, Real.volume_real_Ico, smul_eq_mul]

private lemma detectionMass_eq (π : Fin 2 → ℝ) : assay.detectionMass π = π 0 + π 1 / 2 := by
  simp [CtAssay.detectionMass, Fin.sum_univ_two, assay, CtAssay.ofUnnormalized, div_eq_mul_inv]

private lemma detectedDensity_eq (π : Fin 2 → ℝ) {x : ℝ} (hx : x ∈ Ico 0 assay.limit) :
    assay.detectedDensity π x = assay.detectionMass π := by
  simp only [CtAssay.detectedDensity, indicator_of_mem hx, density_eq_one, mul_one,
    CtAssay.detectionMass]

-- Age-specific densities must be matched to the age of the incidence and detection weights.
example (K : CtAssay 2) (x : Ico 0 K.limit) :
    K.detectedDensity (fun a => if a = 0 then 1 / 4 else 1 / 2) x =
      (1 / 4 * (K.detect 0 : ℝ)) * K.density 0 x +
      (1 / 2 * (K.detect 1 : ℝ)) * K.density 1 x := by
  simp [CtAssay.detectedDensity, x.property, Fin.sum_univ_two]

-- Detection mass is 3/8. Zero is detectable; equality with the limit and larger codes
-- are both negative. A negative numerical Ct is outside the support, not a negative test.
example : assay.observationFactor (fun _ => 1 / 4) 0 = 3 / 8 ∧
    assay.observationFactor (fun _ => 1 / 4) 1 = 5 / 8 ∧
    assay.observationFactor (fun _ => 1 / 4) 2 = 5 / 8 ∧
    assay.observationFactor (fun _ => 1 / 4) (-1) = 0 := by
  have h : assay.limit = 1 := rfl
  have h0 : (0 : ℝ) ∈ Ico 0 assay.limit := by simp [h]
  have hneg : assay.detectedDensity (fun _ => 1 / 4) (-1) = 0 := by
    norm_num [CtAssay.detectedDensity, Set.indicator, Set.mem_Ico, h]
  norm_num [CtAssay.observationFactor, h, hneg, detectedDensity_eq _ h0, detectionMass_eq]

example : assay.likelihood (fun _ => 1 / 4) (fun i : Fin 2 => if i = 0 then 0 else 1) =
    15 / 64 := by
  have h : assay.limit = 1 := rfl
  have h0 : (0 : ℝ) ∈ Ico 0 assay.limit := by simp [h]
  norm_num [CtAssay.likelihood, Fin.prod_univ_two, CtAssay.observationFactor, h,
    detectedDensity_eq _ h0, detectionMass_eq]

-- A density can exceed one: two positives on [0,1/2) have conditional likelihood 4,
-- not the unconditional density product (1/2)^2 for incidence 1/4.
private def halfAssay : CtAssay 1 :=
  CtAssay.ofUnnormalized (1 / 2) (fun _ => ⟨1, by norm_num⟩) (fun _ _ => 1)
    (by intros; norm_num) (fun _ => integrableOn_const (by simp))
    (by intros; norm_num [setIntegral_const, Real.volume_real_Ico, smul_eq_mul])

private def halfReading : Ico 0 halfAssay.limit :=
  ⟨0, by norm_num [halfAssay, CtAssay.ofUnnormalized, Set.mem_Ico]⟩

example : halfAssay.positiveLikelihood (fun _ => 1 / 4) (fun _ : Fin 2 => halfReading) = 4 := by
  norm_num [CtAssay.positiveLikelihood_eq_div_pow, CtAssay.detectedDensity, CtAssay.detectionMass,
    Fin.prod_univ_two, halfReading, halfAssay, CtAssay.ofUnnormalized, Set.indicator, Set.mem_Ico,
    setIntegral_const, Real.volume_real_Ico, smul_eq_mul]

-- With no recent infections all-negative data have likelihood one and conditioning fails.
example : assay.likelihood (fun _ => 0) (fun _ : Fin 2 => 1) = 1 ∧
    ¬ (∫ x, assay.conditionalDensity (fun _ => 0) x) = 1 := by
  have h : assay.limit = 1 := rfl
  constructor
  · norm_num [CtAssay.likelihood, CtAssay.observationFactor, h, detectionMass_eq]
  · rw [assay.integral_conditionalDensity_eq_one_iff _ (fun _ => le_rfl)]
    norm_num [detectionMass_eq]

-- Equal age-specific densities may even hide a change in shape. The two admissible incidence
-- profiles below put all their mass on different days, yet give the same conditional density.
private def young (a : Fin 2) : ℝ := if a = 0 then 1 / 2 else 0
private def old (a : Fin 2) : ℝ := if a = 0 then 0 else 1

example : (¬ ∃ c : ℝ, ∀ a, old a = c * young a) ∧
    (0 < assay.detectionMass young ∧ 0 < assay.detectionMass old) ∧
    ∀ x, assay.conditionalDensity young x = assay.conditionalDensity old x := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨c, hc⟩
    have h := hc 1
    norm_num [young, old] at h
  · norm_num [detectionMass_eq, young, old]
  · intro x
    by_cases hx : x ∈ Ico 0 assay.limit
    · norm_num [CtAssay.conditionalDensity, detectedDensity_eq _ hx, detectionMass_eq, young, old]
    · simp [CtAssay.conditionalDensity, CtAssay.detectedDensity, hx]

-- One infection day contributes to two overlapping windows at different ages. The first
-- observation is detectable and the second is censored: (1/2) * (1 - 1/4) = 3/8.
example : assay.multiDayLikelihood (fun t => if t = 0 then 1 / 2 else 0)
    (fun j : Fin 2 => if j = 0 then 1 else 2) (fun _ => 1)
    (fun j _ => if j = 0 then 0 else 1) = 3 / 8 := by
  have h : assay.limit = 1 := rfl
  have h0 : (0 : ℝ) ∈ Ico 0 assay.limit := by simp [h]
  norm_num [CtAssay.multiDayLikelihood, CtAssay.incidenceWindow, CtAssay.likelihood,
    Fin.prod_univ_two, CtAssay.observationFactor, h, detectedDensity_eq _ h0, detectionMass_eq]

end

end DomainsTest.CrossSectionalCtLikelihood
