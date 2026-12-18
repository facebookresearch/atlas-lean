/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Epidemiology.SISLogisticCutoff

/-!
# Tests for the cutoff of the logistic SIS epidemic with self-infection

We check that the hypothesis `hQ` of `cutoff` holds (every `sisRateMatrix` with nonnegative
parameters is a rate matrix). We then instantiate the theorem at `λ = 2`, `μ = 1`, `ε = 1` and
exercise each conjunct: the stationary laws are probability vectors, stationarity pins down
the law for `N = 1`, and the two limits separate the pre-cutoff and post-cutoff windows.
-/

namespace DomainsTest.Biology.Epidemiology.SISLogisticCutoff

open ProbabilityTheory Filter Topology Matrix
open WantedExt.Biology.Epidemiology.SISLogisticCutoffWanted

/-- Every `sisRateMatrix` with nonnegative parameters is a rate matrix. -/
theorem sisRateMatrix_isRateMatrix (N : ℕ) {lam mu eps : ℝ} (hlam : 0 ≤ lam) (hmu : 0 ≤ mu)
    (heps : 0 ≤ eps) : IsRateMatrix (sisRateMatrix N lam mu eps) where
  nonneg_of_ne := by
    intro i j hij
    have hi : ((i : ℕ) : ℝ) ≤ N := by exact_mod_cast Nat.lt_succ_iff.1 i.isLt
    have hi0 : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
    have hNi : (0 : ℝ) ≤ N - (i : ℕ) := by linarith
    simp only [sisRateMatrix]
    split_ifs with h1 h2 h3
    · positivity
    · positivity
    · exact absurd h3 (Ne.symm hij)
    · exact le_rfl
  sum_row := by
    intro i
    obtain ⟨k, hk⟩ := i
    have hkN : k ≤ N := Nat.lt_succ_iff.1 hk
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    set F : ℕ → ℝ := fun j =>
      (if j = k + 1 then lam * (k : ℝ) * ((N : ℝ) - k) / N + eps * ((N : ℝ) - k) else 0) +
      (if j + 1 = k then mu * k else 0) +
      (if j = k then -(lam * (k : ℝ) * ((N : ℝ) - k) / N + eps * ((N : ℝ) - k) + mu * k)
        else 0) with hF
    have e : ∀ j : Fin (N + 1), sisRateMatrix N lam mu eps ⟨k, hk⟩ j = F j := by
      intro j
      simp only [sisRateMatrix, hF, Fin.ext_iff]
      by_cases h1 : (j : ℕ) = k + 1
      · have h2 : ¬ (j : ℕ) + 1 = k := by omega
        have h3 : ¬ (j : ℕ) = k := by omega
        rw [ite_eq_left h1, ite_eq_left h1, ite_eq_right h2, ite_eq_right h3]
        ring
      · by_cases h2 : (j : ℕ) + 1 = k
        · have h3 : ¬ (j : ℕ) = k := by omega
          rw [ite_eq_right h1, ite_eq_left h2, ite_eq_right h1, ite_eq_left h2, ite_eq_right h3]
          ring
        · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h1, ite_eq_right h2]
          ring
    rw [Finset.sum_congr rfl fun j _ => e j, Fin.sum_univ_eq_sum_range F (N + 1), hF]
    simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_range]
    rcases Nat.lt_or_ge k N with h | h
    · cases k with
      | zero => simp [h]
      | succ k =>
        simp only [Nat.add_right_cancel_iff, Finset.sum_ite_eq', Finset.mem_range]
        simp [h, show k < N + 1 by omega, show k + 1 < N + 1 by omega]
    · obtain rfl : k = N := by omega
      cases k with
      | zero => simp
      | succ k =>
        simp only [Nat.add_right_cancel_iff, Finset.sum_ite_eq', Finset.mem_range]
        simp

/-- The concrete instance `λ = 2`, `μ = 1`, `ε = 1` of the cutoff theorem. -/
theorem cutoff_two_one_one :
    ∃ π : (N : ℕ) → Fin (N + 1) → ℝ,
      (∀ N x, 0 ≤ π N x) ∧
      (∀ N, ∑ x, π N x = 1) ∧
      (∀ N, (π N) ᵥ* sisRateMatrix N 2 1 1 = 0) ∧
      ∃ w : ℝ, 0 < w ∧
        Tendsto (fun s : ℝ => liminf (fun N : ℕ =>
          worstTV N 2 1 1 (cutoffTime N 2 1 1 - s * w) (π N)) atTop) atTop (𝓝 1) ∧
        Tendsto (fun s : ℝ => limsup (fun N : ℕ =>
          worstTV N 2 1 1 (cutoffTime N 2 1 1 + s * w) (π N)) atTop) atTop (𝓝 0) :=
  cutoff 2 1 1 (by norm_num) (by norm_num) (by norm_num)
    fun N => sisRateMatrix_isRateMatrix N (by norm_num) (by norm_num) (by norm_num)

/-- Nonnegativity and normalization: every stationary probability is at most `1`. -/
example : ∃ π : (N : ℕ) → Fin (N + 1) → ℝ, ∀ N x, 0 ≤ π N x ∧ π N x ≤ 1 := by
  obtain ⟨π, h0, h1, -⟩ := cutoff_two_one_one
  refine ⟨π, fun N x => ⟨h0 N x, ?_⟩⟩
  rw [← h1 N]
  exact Finset.single_le_sum (fun y _ => h0 N y) (Finset.mem_univ x)

/-- Stationarity: for `N = 1` the up-rate from `0` and the down-rate from `1` are both `1`, so
the stationary law is uniform. -/
example : ∃ π : (N : ℕ) → Fin (N + 1) → ℝ, π 1 0 = 1 / 2 ∧ π 1 1 = 1 / 2 := by
  obtain ⟨π, -, h1, h2, -⟩ := cutoff_two_one_one
  refine ⟨π, ?_⟩
  have hs := h1 1
  have hq := congrFun (h2 1) 0
  simp [Fin.sum_univ_succ] at hs
  simp [vecMul, dotProduct, Fin.sum_univ_succ, sisRateMatrix] at hq
  constructor <;> linarith

/-- The window conjuncts: for some window shift `s`, the chains are still far from equilibrium
before the cutoff time and already close to it after. -/
example : ∃ π : (N : ℕ) → Fin (N + 1) → ℝ, ∃ w : ℝ, 0 < w ∧ ∃ s : ℝ,
    1 / 2 < liminf (fun N : ℕ => worstTV N 2 1 1 (cutoffTime N 2 1 1 - s * w) (π N)) atTop ∧
    limsup (fun N : ℕ => worstTV N 2 1 1 (cutoffTime N 2 1 1 + s * w) (π N)) atTop < 1 / 2 := by
  obtain ⟨π, -, -, -, w, hw, hlo, hhi⟩ := cutoff_two_one_one
  obtain ⟨s, hs1, hs2⟩ := ((hlo.eventually (lt_mem_nhds (by norm_num : (1 : ℝ) / 2 < 1))).and
    (hhi.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))).exists
  exact ⟨π, w, hw, s, hs1, hs2⟩

end DomainsTest.Biology.Epidemiology.SISLogisticCutoff
