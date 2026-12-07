/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Numerical.StochasticConvergenceOrder
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.Tactic.NormNum

open MeasureTheory Filter MathlibExt.Analysis.Numerical
open scoped ENNReal Topology

-- The exact terminal value is zero; the coupled approximation has absolute error `1/N`.
example {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] :
    HasStrongConvergenceOrder μ (fun _ ↦ 0) (fun N _ ↦ (N : ℝ)⁻¹) 1 := by
  refine ⟨zero_lt_one, aemeasurable_const, fun _ _ ↦ aemeasurable_const,
    1, zero_le_one, 1, Nat.zero_lt_one, ?_⟩
  intro N _
  refine ⟨integrable_const _, ?_⟩
  have hN : 0 ≤ (N : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg N)
  simp [integral_const, probReal_univ, abs_of_nonneg hN, Real.rpow_neg_one]

-- The identity test has bias `1/N` between the point masses at `1/N` and zero.
example :
    HasWeakConvergenceOrder (Measure.dirac (0 : ℝ)).toProbabilityMeasure
      (fun N ↦ (Measure.dirac ((N : ℝ)⁻¹)).toProbabilityMeasure) {id} 1 := by
  refine ⟨zero_lt_one, ?_⟩
  intro g hg
  obtain rfl : g = id := Set.mem_singleton_iff.mp hg
  refine ⟨?_, 1, zero_le_one, 1, Nat.zero_lt_one, ?_⟩
  · change Integrable (id : ℝ → ℝ) (Measure.dirac 0)
    exact integrable_dirac (by simp)
  · intro N _
    change Integrable (id : ℝ → ℝ) (Measure.dirac ((N : ℝ)⁻¹)) ∧
      |(∫ x, id x ∂(Measure.dirac ((N : ℝ)⁻¹))) - (∫ x, id x ∂(Measure.dirac (0 : ℝ)))| ≤
        1 * (N : ℝ) ^ (-(1 : ℝ))
    refine ⟨integrable_dirac (by simp), ?_⟩
    have hN : 0 ≤ (N : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg N)
    simp [integral_dirac, abs_of_nonneg hN, Real.rpow_neg_one]

private theorem not_eventually_one_le_rate {γ C : ℝ} {N₀ : ℕ} (hγ : 0 < γ)
    (h : ∀ N ≥ N₀, (1 : ℝ) ≤ C * (N : ℝ) ^ (-γ)) : False := by
  have hzero : Tendsto (fun N : ℕ ↦ (N : ℝ) ^ (-γ)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop hγ).comp tendsto_natCast_atTop_atTop
  have hlim : Tendsto (fun N : ℕ ↦ C * (N : ℝ) ^ (-γ)) atTop (𝓝 0) := by
    simpa only [mul_zero] using hzero.const_mul C
  obtain ⟨M, hM⟩ := eventually_atTop.1 (hlim.eventually_lt_const zero_lt_one)
  exact (not_lt_of_ge (h (max M N₀) (le_max_right _ _))) (hM _ (le_max_left _ _))

-- The fair measure and map symmetry follow the finite fixture in
-- MathlibExtTest/Probability/Statistics/MultipleTesting/KnockoffFDR.lean.
private noncomputable def fairCoin : Measure Bool :=
  (1 / 2 : ENNReal) • (Measure.dirac true + Measure.dirac false)

private instance isProbabilityMeasure_fairCoin : IsProbabilityMeasure fairCoin := ⟨by
  simp only [fairCoin, smul_apply, add_apply, Measure.dirac_apply_of_mem (Set.mem_univ _),
    smul_eq_mul, div_eq_mul_inv, one_mul]
  rw [show (1 : ENNReal) + 1 = 2 by norm_num]
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)⟩

private noncomputable def bit (b : Bool) : ℝ := if b then 1 else 0

private noncomputable def complementBit (b : Bool) : ℝ := bit (!b)

-- The marginal laws coincide and signed errors cancel, but the coupled absolute error is one.
example :
    fairCoin.map bit = fairCoin.map complementBit ∧
    (∫ b, complementBit b - bit b ∂fairCoin) = 0 ∧
    (∫ b, |complementBit b - bit b| ∂fairCoin) = 1 ∧
    ∀ γ : ℝ, ¬ HasStrongConvergenceOrder fairCoin bit (fun _ ↦ complementBit) γ := by
  have habs : (∫ b, |complementBit b - bit b| ∂fairCoin) = 1 := by
    have hfun : (fun b : Bool ↦ |complementBit b - bit b|) = fun _ ↦ (1 : ℝ) := by
      funext b
      cases b <;> norm_num [complementBit, bit]
    rw [hfun, integral_const, probReal_univ, one_smul]
  refine ⟨?_, ?_, habs, ?_⟩
  · have hm : Measurable bit := measurable_of_countable _
    have hn : Measurable complementBit := measurable_of_countable _
    rw [fairCoin, Measure.map_smul _ hm.aemeasurable, Measure.map_smul _ hn.aemeasurable,
      Measure.map_add _ _ hm, Measure.map_add _ _ hn]
    simp only [Measure.map_dirac' hm, Measure.map_dirac' hn, complementBit, Bool.not_true,
      Bool.not_false]
    rw [add_comm]
  · rw [fairCoin, integral_smul_measure, integral_add_measure (integrable_dirac (by simp))
      (integrable_dirac (by simp)), integral_dirac, integral_dirac]
    norm_num [complementBit, bit]
  · intro γ h
    obtain ⟨hγ, _, _, C, _, N₀, _, hN⟩ := h
    apply not_eventually_one_le_rate (C := C) (N₀ := N₀) hγ
    intro N hNN₀
    simpa only [habs] using (hN N hNN₀).2

private noncomputable def pointLaw (x : ℝ) : ProbabilityMeasure ℝ :=
  (Measure.dirac x).toProbabilityMeasure

private theorem integrable_pointLaw (f : ℝ → ℝ) (x : ℝ) :
    Integrable f (pointLaw x : Measure ℝ) := by
  change Integrable f (Measure.dirac x)
  exact integrable_dirac (by simp)

private theorem integral_pointLaw (f : ℝ → ℝ) (x : ℝ) :
    (∫ y, f y ∂(pointLaw x : Measure ℝ)) = f x := by
  change (∫ y, f y ∂(Measure.dirac x)) = f x
  rw [integral_dirac]

-- The identity-test bias is constantly negative, and its absolute value does not decay.
example :
    ((∫ x, id x ∂(pointLaw 0 : Measure ℝ)) - (∫ x, id x ∂(pointLaw 1 : Measure ℝ))) = -1 ∧
    ∀ β : ℝ, ¬ HasWeakConvergenceOrder (pointLaw 1) (fun _ ↦ pointLaw 0) {id} β := by
  have hbias :
      ((∫ x, id x ∂(pointLaw 0 : Measure ℝ)) - (∫ x, id x ∂(pointLaw 1 : Measure ℝ))) = -1 := by
    simp [integral_pointLaw]
  refine ⟨hbias, ?_⟩
  intro β h
  obtain ⟨hβ, hg⟩ := h
  obtain ⟨_, C, _, N₀, _, hN⟩ := hg id (by simp)
  apply not_eventually_one_le_rate (C := C) (N₀ := N₀) hβ
  intro N hNN₀
  simpa only [hbias, abs_neg, abs_one] using (hN N hNN₀).2

private noncomputable def inverseGridLaw (N : ℕ) : ProbabilityMeasure ℝ :=
  pointLaw ((N : ℝ)⁻¹)

private noncomputable def scaledId (k : ℕ) (x : ℝ) : ℝ := (k : ℝ) * x

private theorem scaledId_bias (k N : ℕ) :
    |(∫ x, scaledId k x ∂(inverseGridLaw N : Measure ℝ)) -
      (∫ x, scaledId k x ∂(pointLaw 0 : Measure ℝ))| = (k : ℝ) * (N : ℝ)⁻¹ := by
  have h : 0 ≤ (k : ℝ) * (N : ℝ)⁻¹ :=
    mul_nonneg (Nat.cast_nonneg k) (inv_nonneg.mpr (Nat.cast_nonneg N))
  simp only [inverseGridLaw, integral_pointLaw, scaledId, mul_zero, sub_zero, abs_of_nonneg h]

-- Every scaled identity has first order. Allowing a different cutoff per test still
-- cannot make a common constant dominate the unbounded slopes.
example :
    HasWeakConvergenceOrder (pointLaw 0) inverseGridLaw (Set.range scaledId) 1 ∧
    ¬ (∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ, ∃ N₀ : ℕ, 0 < N₀ ∧ ∀ N ≥ N₀,
      |(∫ x, scaledId k x ∂(inverseGridLaw N : Measure ℝ)) -
        (∫ x, scaledId k x ∂(pointLaw 0 : Measure ℝ))| ≤ C * (N : ℝ) ^ (-(1 : ℝ))) := by
  constructor
  · refine ⟨zero_lt_one, ?_⟩
    rintro _ ⟨k, rfl⟩
    refine ⟨integrable_pointLaw _ _, (k : ℝ), Nat.cast_nonneg k, 1, Nat.zero_lt_one, ?_⟩
    intro N _
    refine ⟨integrable_pointLaw _ _, ?_⟩
    simp only [scaledId_bias, Real.rpow_neg_one, le_refl]
  · rintro ⟨C, _, hC⟩
    obtain ⟨k, hk⟩ := exists_nat_gt C
    obtain ⟨N₀, hN₀, hbound⟩ := hC k
    have h := hbound N₀ le_rfl
    rw [scaledId_bias, Real.rpow_neg_one] at h
    have hpos : 0 < (N₀ : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr hN₀)
    exact (not_le_of_gt hk) (le_of_mul_le_mul_right h hpos)
