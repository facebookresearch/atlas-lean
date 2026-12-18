/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.ComputationalBiology.CommunityRecoveryLocalityRingGraphExistsWorstCaseErrorTendstoZero
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Achievability on rings at the threshold sampling rate

The examples apply
`WantedExt.Biology.ComputationalBiology.CommunityRecoveryLocalityWanted.ringGraph_exists_worstCaseError_tendsto_zero`
with the sampling rate `λ n = (1 + ε) m* / |E(R_r)|`, which makes the expected sample size equal
to `(1 + ε) m*`. They give vanishing worst-case error for every radius with `r n ≥ (log n) ^ 3`,
a concrete instance with error rate `θ = 1/4`, `ε = 1` and the complete ring `r n = n`, and
check that the estimators are eventually not constant: a constant estimator has worst-case
error `1`.

Source: Chen, Kamath, Suh and Tse, "Community Recovery in Graphs with Locality", ICML 2016;
arXiv:1602.03828, Theorem 1 (achievability part), equations (5)–(6).
-/

namespace DomainsTest.Biology.ComputationalBiology
namespace CommunityRecoveryLocalityRingGraphExistsWorstCaseErrorTendstoZero

open Filter Topology
open Domains.Biology.ComputationalBiology.CommunityRecoveryLocality
open WantedExt.Biology.ComputationalBiology.CommunityRecoveryLocalityWanted
open scoped NNReal

/-- The sampling rate `(1 + ε) m* / |E(R_r)|` on the ring `ringGraph n (r n)`. -/
noncomputable def thresholdRate (r : ℕ → ℕ) (θ : unitInterval) (ε : ℝ) (n : ℕ) : ℝ≥0 :=
  Real.toNNReal ((1 + ε) * ringThreshold n θ / (ringGraph n (r n)).edgeFinset.card)

/-- The ring with `n ≥ 2` vertices and radius `r ≥ 1` has an edge. -/
theorem card_edgeFinset_pos {n r : ℕ} (hn : 2 ≤ n) (hr : 1 ≤ r) :
    0 < (ringGraph n r).edgeFinset.card := by
  rw [Finset.card_pos]
  refine ⟨s(⟨0, by omega⟩, ⟨1, by omega⟩), ?_⟩
  rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
  refine ⟨fun h => by simp [Fin.ext_iff] at h, Or.inr ?_⟩
  rw [Fin.sub_val_of_le (by simp [Fin.le_def])]
  simpa using hr

/-- At the threshold sampling rate the expected sample size is at least `(1 + ε) m*`. -/
theorem le_sampleSize_thresholdRate (r : ℕ → ℕ) (θ : unitInterval) (ε : ℝ) {n : ℕ}
    (hE : 0 < (ringGraph n (r n)).edgeFinset.card) :
    (1 + ε) * ringThreshold n θ ≤ sampleSize (ringGraph n (r n)) (thresholdRate r θ ε n) := by
  have hE' : (0 : ℝ) < (ringGraph n (r n)).edgeFinset.card := by exact_mod_cast hE
  unfold sampleSize thresholdRate
  rw [Real.coe_toNNReal']
  calc (1 + ε) * ringThreshold n θ
      = (1 + ε) * ringThreshold n θ / (ringGraph n (r n)).edgeFinset.card *
          (ringGraph n (r n)).edgeFinset.card := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) hE'.le

/-- **Threshold sampling rate.** For every radius with `r n ≥ (log n) ^ 3` eventually, sampling at
the rate `(1 + ε) m* / |E(R_r)|` allows estimators with worst-case error tending to `0`. -/
theorem exists_tendsto_zero_thresholdRate {θ : unitInterval} (hθ₀ : 0 < (θ : ℝ))
    (hθ₁ : (θ : ℝ) < 1 / 2) {ε : ℝ} (hε : 0 < ε) (r : ℕ → ℕ)
    (hr : ∀ᶠ n : ℕ in atTop, Real.log n ^ 3 ≤ r n) :
    ∃ ψ : ∀ n : ℕ, ((ringGraph n (r n)).edgeSet → SampleList Bool) → Fin n → Bool,
      Tendsto (fun n => worstCaseError
        (pairwiseLaw (ringGraph n (r n)) (thresholdRate r θ ε n) θ) (ψ n)) atTop (𝓝 0) := by
  have hlog : ∀ᶠ n : ℕ in atTop, 1 ≤ Real.log n :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1
  refine ringGraph_exists_worstCaseError_tendsto_zero hθ₀ hθ₁ hε one_pos r _
    (by simpa using hr) ?_
  filter_upwards [hr, hlog, eventually_ge_atTop 2] with n hrn hlogn hn
  have h1 : (1 : ℝ) ≤ r n := hlogn.trans ((le_self_pow₀ hlogn (by norm_num)).trans hrn)
  exact le_sampleSize_thresholdRate r θ ε (card_edgeFinset_pos hn (by exact_mod_cast h1))

/-- The error rate `θ = 1/4`. -/
noncomputable def quarter : unitInterval := ⟨1 / 4, by norm_num, by norm_num⟩

/-- **A concrete instance.** With error rate `1/4`, `ε = 1` and the complete ring `r n = n`,
sampling at the threshold rate allows estimators with worst-case error tending to `0`. -/
theorem exists_tendsto_zero_quarter :
    ∃ ψ : ∀ n : ℕ, ((ringGraph n n).edgeSet → SampleList Bool) → Fin n → Bool,
      Tendsto (fun n => worstCaseError
        (pairwiseLaw (ringGraph n n) (thresholdRate (fun n => n) quarter 1 n) quarter) (ψ n))
        atTop (𝓝 0) := by
  have hr : ∀ᶠ n : ℕ in atTop, Real.log n ^ 3 ≤ ((fun n : ℕ => n) n : ℝ) := by
    have h := (Real.isLittleO_pow_log_id_atTop (n := 3)).bound one_pos
    filter_upwards [tendsto_natCast_atTop_atTop.eventually h] with n hn
    simp only [Real.norm_eq_abs, id, one_mul] at hn
    exact (le_abs_self _).trans (hn.trans_eq (abs_of_nonneg (Nat.cast_nonneg n)))
  exact exists_tendsto_zero_thresholdRate (θ := quarter) (by norm_num [quarter])
    (by norm_num [quarter]) one_pos (fun n => n) hr

/-- **The estimators are not trivial.** Any estimators with worst-case error tending to `0` are
eventually not constant, since a constant estimator has worst-case error `1` once `n ≥ 2`. -/
theorem eventually_ne_const {r : ℕ → ℕ} {lam : ℕ → ℝ≥0} {θ : unitInterval}
    (ψ : ∀ n : ℕ, ((ringGraph n (r n)).edgeSet → SampleList Bool) → Fin n → Bool)
    (hψ : Tendsto (fun n => worstCaseError (pairwiseLaw (ringGraph n (r n)) (lam n) θ) (ψ n))
      atTop (𝓝 0)) :
    ∀ᶠ n : ℕ in atTop, ∀ X₀ : Fin n → Bool, ψ n ≠ fun _ => X₀ := by
  filter_upwards [(tendsto_order.1 hψ).2 1 one_pos, eventually_ge_atTop 2] with n hn h2 X₀ h
  rw [h, worstCaseError_const (i := ⟨0, by omega⟩) (j := ⟨1, by omega⟩)
    (by simp [Fin.ext_iff])] at hn
  exact lt_irrefl _ hn

/-- The estimators of the concrete instance are eventually not constant. -/
theorem exists_tendsto_zero_quarter_ne_const :
    ∃ ψ : ∀ n : ℕ, ((ringGraph n n).edgeSet → SampleList Bool) → Fin n → Bool,
      Tendsto (fun n => worstCaseError
        (pairwiseLaw (ringGraph n n) (thresholdRate (fun n => n) quarter 1 n) quarter) (ψ n))
        atTop (𝓝 0) ∧ ∀ᶠ n : ℕ in atTop, ∀ X₀ : Fin n → Bool, ψ n ≠ fun _ => X₀ := by
  obtain ⟨ψ, hψ⟩ := exists_tendsto_zero_quarter
  exact ⟨ψ, hψ, eventually_ne_const (r := fun n => n) ψ hψ⟩

end CommunityRecoveryLocalityRingGraphExistsWorstCaseErrorTendstoZero
end DomainsTest.Biology.ComputationalBiology
