/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Dynamics.QuasispeciesSharpPeakQuasispeciesSharpPeak
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.NormNum

/-! # Tests for the quasispecies distribution of the sharp-peak Galton–Watson process -/

namespace DomainsTest.Biology.Dynamics.QuasispeciesSharpPeakQuasispeciesSharpPeak

open MeasureTheory Filter Topology
open Domains.Biology.Dynamics.QuasispeciesSharpPeak
open WantedExt.Biology.QuasispeciesSharpPeakWanted

private def master : Genotype 2 1 := fun _ => 0

private def mutant : Genotype 2 1 := fun _ => 1

/-- Class frequencies of a two-genotype population. -/
example :
    classFreq 2 1 master 0 (fun v => if v = master then 2 else 3) = 2 / 5 ∧
      classFreq 2 1 master 1 (fun v => if v = master then 2 else 3) = 3 / 5 ∧
      classFreq 2 1 master 2 (fun v => if v = master then 2 else 3) = 0 := by
  have hu : (Finset.univ : Finset (Genotype 2 1)) = {master, mutant} := by decide
  have h0 : hammingClass 2 1 master 0 = {master} := by decide
  have h1 : hammingClass 2 1 master 1 = {mutant} := by decide
  have h2 : hammingClass 2 1 master 2 = ∅ := by decide
  have hne : mutant ≠ master := by decide
  norm_num [classFreq, totalPop, hu, h0, h1, h2, hne, Ne.symm hne]

private theorem exp_neg_log_two : Real.exp (-Real.log 2) = 1 / 2 := by
  rw [Real.exp_neg, Real.exp_log (by norm_num)]
  norm_num

/-- At the threshold `σe^{-a} = 1` the quasispecies weights vanish. -/
example (k : ℕ) : quasispeciesLimit 2 (Real.log 2) k = 0 := by
  rw [quasispeciesLimit, exp_neg_log_two]
  norm_num

private theorem quasispeciesLimit_three_log_two :
    quasispeciesLimit 3 (Real.log 2) 0 = 1 / 4 := by
  let f : ℕ → ℝ := fun i => if 1 ≤ i then (3 : ℝ)⁻¹ ^ i else 0
  have hf' := summable_geometric_of_lt_one
    (show 0 ≤ (3 : ℝ)⁻¹ by norm_num) (show (3 : ℝ)⁻¹ < 1 by norm_num)
  have hf : Summable f := by
    refine hf'.congr_cofinite ?_
    filter_upwards [Filter.eventually_cofinite_ne (0 : ℕ)] with i hi
    exact (ite_eq_left (Nat.one_le_iff_ne_zero.2 hi)).symm
  have hs : (∑' i : ℕ, f i) = 1 / 2 := by
    rw [hf.tsum_eq_zero_add]
    simp only [f, show ¬1 ≤ (0 : ℕ) by omega, ite_false, zero_add, Nat.le_add_left, ite_true]
    rw [show (fun i : ℕ => (3 : ℝ)⁻¹ ^ (i + 1)) = fun i => (3 : ℝ)⁻¹ * 3⁻¹ ^ i by
      funext i
      rw [pow_succ']]
    rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    norm_num
  rw [quasispeciesLimit, exp_neg_log_two]
  simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, mul_one, one_div, ← inv_pow]
  change (3 * (2 : ℝ)⁻¹ - 1) * (∑' i, f i) = (4 : ℝ)⁻¹
  rw [hs]
  norm_num

section Corollaries

variable {ℓ : ℕ → ℕ} {q : ℕ → ℝ} {Ω : ℕ → Type*} [∀ j, MeasurableSpace (Ω j)]
  {P : ∀ j, Measure (Ω j)} [∀ j, IsProbabilityMeasure (P j)] {wstar : ∀ j, Genotype 2 (ℓ j)}
  {X : ∀ j, ℕ → Ω j → (Genotype 2 (ℓ j) → ℕ)} {ξ : ∀ j, ℕ → Genotype 2 (ℓ j) → ℕ → Ω j → ℕ}
  {μ : ∀ j, ℕ → Genotype 2 (ℓ j) → ℕ → ℕ → Ω j → Genotype 2 (ℓ j)}

/-- Survival: binary sharp-peak processes with `σ = 3` and `ℓq → log 2` survive with positive
probability. -/
example (hℓ : Tendsto ℓ atTop atTop) (hq : Tendsto q atTop (𝓝 0))
    (hℓq : Tendsto (fun j => (ℓ j : ℝ) * q j) atTop (𝓝 (Real.log 2)))
    (hℓpos : ∀ j, 1 ≤ ℓ j) (hqmem : ∀ j, 0 < q j ∧ q j < 1)
    (hmodel : ∀ j, IsSharpPeakProcess (P j) 2 (ℓ j) 3 (q j) (wstar j) (X j) (ξ j) (μ j)) :
    ∀ j, 0 < (P j).real (survivalSet 2 (ℓ j) (X j)) :=
  (quasispecies_sharp_peak 2 le_rfl 3 (Real.log 2) (by norm_num) (Real.log_pos (by norm_num))
    ℓ q hℓ hq hℓq hℓpos hqmem Ω P wstar X ξ μ hmodel).1

/-- Error threshold: with `σ = 3/2` and `ℓq → log 2`, so `σe^{-a} = 3/4 ≤ 1`, the frequency of
every Hamming class has almost sure limits on survival that vanish along the sequence. -/
example (hℓ : Tendsto ℓ atTop atTop) (hq : Tendsto q atTop (𝓝 0))
    (hℓq : Tendsto (fun j => (ℓ j : ℝ) * q j) atTop (𝓝 (Real.log 2)))
    (hℓpos : ∀ j, 1 ≤ ℓ j) (hqmem : ∀ j, 0 < q j ∧ q j < 1)
    (hmodel : ∀ j, IsSharpPeakProcess (P j) 2 (ℓ j) (3 / 2) (q j) (wstar j) (X j) (ξ j) (μ j))
    (k : ℕ) :
    ∃ L : ℕ → ℝ, (∀ j, ∀ᵐ ω ∂(ProbabilityTheory.cond (P j) (survivalSet 2 (ℓ j) (X j))),
      Tendsto (fun n => classFreq 2 (ℓ j) (wstar j) k (X j n ω)) atTop (𝓝 (L j))) ∧
      Tendsto L atTop (𝓝 0) :=
  (quasispecies_sharp_peak 2 le_rfl (3 / 2) (Real.log 2) (by norm_num)
    (Real.log_pos (by norm_num)) ℓ q hℓ hq hℓq hℓpos hqmem Ω P wstar X ξ μ hmodel).2.1
    (by rw [exp_neg_log_two]; norm_num) k

/-- Quasispecies regime: with `σ = 3` and `ℓq → log 2`, so `σe^{-a} = 3/2 > 1`, the frequency
of the master class has almost sure limits on survival that tend to `1/4`. -/
example (hℓ : Tendsto ℓ atTop atTop) (hq : Tendsto q atTop (𝓝 0))
    (hℓq : Tendsto (fun j => (ℓ j : ℝ) * q j) atTop (𝓝 (Real.log 2)))
    (hℓpos : ∀ j, 1 ≤ ℓ j) (hqmem : ∀ j, 0 < q j ∧ q j < 1)
    (hmodel : ∀ j, IsSharpPeakProcess (P j) 2 (ℓ j) 3 (q j) (wstar j) (X j) (ξ j) (μ j)) :
    ∃ L : ℕ → ℝ, (∀ j, ∀ᵐ ω ∂(ProbabilityTheory.cond (P j) (survivalSet 2 (ℓ j) (X j))),
      Tendsto (fun n => classFreq 2 (ℓ j) (wstar j) 0 (X j n ω)) atTop (𝓝 (L j))) ∧
      Tendsto L atTop (𝓝 (1 / 4)) := by
  obtain ⟨L, hL, hlim⟩ := (quasispecies_sharp_peak 2 le_rfl 3 (Real.log 2) (by norm_num)
    (Real.log_pos (by norm_num)) ℓ q hℓ hq hℓq hℓpos hqmem Ω P wstar X ξ μ hmodel).2.2
    (by rw [exp_neg_log_two]; norm_num) 0
  exact ⟨L, hL, quasispeciesLimit_three_log_two ▸ hlim⟩

end Corollaries

end DomainsTest.Biology.Dynamics.QuasispeciesSharpPeakQuasispeciesSharpPeak
