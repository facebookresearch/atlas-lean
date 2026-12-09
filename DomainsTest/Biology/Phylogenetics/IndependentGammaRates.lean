/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/


module

import Domains.Biology.Phylogenetics.IndependentGammaRates
import MathlibExt.Probability.Distributions.GammaMoments

/-! # Tests of the independent gamma rates relaxed clock

A two-branch clock with durations `1` and `2`, base rate `2` and variance-increase parameter
`1 / 2`, on the product of the two branch gamma laws. The branches have shapes `4` and `8` at
rate `2`; the tests check the per-branch mean, variance and average-rate identity, the
singleton path law, the two-piece path law of total expected length `6`, and the mean of the
total effective length derived from that law.
-/

namespace DomainsTest.Biology.Phylogenetics.IndependentGammaRates

open MeasureTheory ProbabilityTheory
open scoped BigOperators
open Domains.Biology.Phylogenetics.IndependentGammaRates

-- Two branches with durations 1 and 2, base rate 2, variance-increase parameter 1/2.
private noncomputable def Δ : Fin 2 → ℝ := ![1, 2]
private noncomputable def c : ℝ := 2
private noncomputable def ℓ : Fin 2 → ℝ := fun i => c * Δ i
private noncomputable def v : ℝ := 1 / 2
private noncomputable def μ : Fin 2 → Measure ℝ := fun i => gammaMeasure (ℓ i / v) (1 / v)
private noncomputable def P : Measure (Fin 2 → ℝ) := Measure.pi μ
private noncomputable def B : Fin 2 → (Fin 2 → ℝ) → ℝ := fun i ω => ω i

private theorem hΔ : ∀ i, 0 < Δ i := by
  intro i
  fin_cases i <;> norm_num [Δ]

private theorem hc : 0 < c := by norm_num [c]

private theorem hℓ : ∀ i, ℓ i = c * Δ i := fun _ => rfl

private theorem hv : 0 < v := by norm_num [v]

private theorem hrate : 0 < 1 / v := by norm_num [v]

private theorem hℓpos : ∀ i, 0 < ℓ i := fun i => by rw [hℓ i]; exact mul_pos hc (hΔ i)

private instance instProb : ∀ i, IsProbabilityMeasure (μ i) :=
  fun i => isProbabilityMeasure_gammaMeasure (div_pos (hℓpos i) hv) hrate

private instance instP : IsProbabilityMeasure P := by
  unfold P
  infer_instance

-- Coordinate evaluations on a product of probability measures are mutually independent.
private theorem hindep : iIndepFun B P :=
  iIndepFun_pi (X := fun _ => (id : ℝ → ℝ)) (fun _ => measurable_id.aemeasurable)

-- The `i`-th coordinate has the `i`-th branch gamma law.
private theorem hlaw : ∀ i, HasLaw (B i) (gammaMeasure (ℓ i / v) (1 / v)) P :=
  fun i => (measurePreserving_eval μ i).hasLaw

private theorem igr :
    (∀ e, (∫ ω, B e ω ∂P) = ℓ e ∧ variance (B e) P = v * ℓ e ∧
      ∀ ω, c * B e ω / ℓ e = B e ω / Δ e) ∧
    (∀ s : Finset (Fin 2), s.Nonempty →
      HasLaw (fun ω => ∑ e ∈ s, B e ω)
        (gammaMeasure ((∑ e ∈ s, ℓ e) / v) (1 / v)) P) :=
  independent_gamma_rates_laws P Δ ℓ B c v hΔ hc hℓ hv hindep hlaw

-- Branch 0 has expected length 2: mean 2 and variance 1.
private theorem branch0_moments : (∫ ω, B 0 ω ∂P) = 2 ∧ variance (B 0) P = 1 := by
  obtain ⟨hm, hvar, -⟩ := igr.1 0
  have hℓ0 : ℓ 0 = 2 := by norm_num [ℓ, Δ, c]
  have hvℓ0 : v * ℓ 0 = 1 := by norm_num [ℓ, Δ, c, v]
  rw [hm, hvar]
  exact ⟨hℓ0, hvℓ0⟩

-- Branch 1 has expected length 4: mean 4 and variance 2.
private theorem branch1_moments : (∫ ω, B 1 ω ∂P) = 4 ∧ variance (B 1) P = 2 := by
  obtain ⟨hm, hvar, -⟩ := igr.1 1
  have hℓ1 : ℓ 1 = 4 := by norm_num [ℓ, Δ, c]
  have hvℓ1 : v * ℓ 1 = 2 := by norm_num [ℓ, Δ, c, v]
  rw [hm, hvar]
  exact ⟨hℓ1, hvℓ1⟩

-- The average-rate identity at an effective length of 5 on branch 0.
private theorem branch0_rate_num : c * B 0 (fun _ => 5) / ℓ 0 = 5 := by
  have h := (igr.1 0).2.2 (fun _ => 5)
  have hΔ0 : Δ 0 = 1 := by norm_num [Δ]
  rw [h]
  simp only [B, hΔ0]
  norm_num

-- A singleton path recovers the branch law: shape 8 at rate 2.
private theorem singleton_path : HasLaw (B 1) (gammaMeasure 8 2) P := by
  have h := igr.2 {1} (Finset.singleton_nonempty 1)
  simp only [Finset.sum_singleton] at h
  have hℓ1 : ℓ 1 / v = 8 := by norm_num [ℓ, Δ, c, v]
  have hrv : 1 / v = 2 := by norm_num [v]
  rw [hℓ1, hrv] at h
  exact h

-- The two independent pieces sum to the undivided-branch law: total expected length 6,
-- hence shape 12 at rate 2.
private theorem pair_path : HasLaw (fun ω => B 0 ω + B 1 ω) (gammaMeasure 12 2) P := by
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have h := igr.2 {0, 1} ⟨0, by simp⟩
  simp only [Finset.sum_pair h01] at h
  have hsum : (ℓ 0 + ℓ 1) / v = 12 := by norm_num [ℓ, Δ, c, v]
  have hrv : 1 / v = 2 := by norm_num [v]
  rw [hsum, hrv] at h
  exact h

-- Corollary: the total effective length has mean 6.
private theorem total_mean : (∫ ω, (B 0 ω + B 1 ω) ∂P) = 6 := by
  have h := pair_path.integral_eq
  rw [integral_id_gammaMeasure (by norm_num) (by norm_num),
    show (12 : ℝ) / 2 = 6 by norm_num] at h
  exact h

end DomainsTest.Biology.Phylogenetics.IndependentGammaRates
