/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.ComputationalBiology.CommunityRecoveryLocalityRingCliquesWorstCaseErrorTendstoOne

/-!
# Tests for the converse on rings
-/

namespace DomainsTest.Biology.ComputationalBiology.CommunityRecoveryLocalityRingCliques

open Filter Topology
open MathlibExt.InformationTheory
open MathlibExt.Quantum.ClassicalFuchsVanDeGraaf (bhattacharyyaCoeff)
open Domains.Biology.ComputationalBiology.CommunityRecoveryLocality
open WantedExt.Biology.ComputationalBiology.CommunityRecoveryLocalityWanted
open scoped NNReal

private noncomputable def quarter : unitInterval := ⟨1 / 4, by norm_num, by norm_num⟩

private lemma threshold_pos (n : ℕ) (hn : 2 ≤ n) : 0 < lwiseThreshold n 2 quarter := by
  rw [lwiseThreshold_two n (by norm_num [quarter]) (by norm_num [quarter])]
  apply ringThreshold_pos hn <;> norm_num [quarter]

private lemma threshold_three_pos (n : ℕ) (hn : 2 ≤ n) : 0 < lwiseThreshold n 3 quarter := by
  let P := lwiseP0 3 (quarter : ℝ)
  let Q := lwiseP1 3 (quarter : ℝ)
  have hP : P = ![7 / 16, 3 / 8, 3 / 16] := by
    funext i
    fin_cases i <;> norm_num [P, lwiseP0, binomialMass, quarter, Nat.choose]
  have hQ : Q = ![3 / 16, 3 / 8, 7 / 16] := by
    funext i
    fin_cases i <;> norm_num [Q, lwiseP1, binomialMass, quarter, Nat.choose]
  have hP0 (i : Fin 3) : 0 ≤ P i := by rw [hP]; fin_cases i <;> norm_num
  have hQ0 (i : Fin 3) : 0 ≤ Q i := by rw [hQ]; fin_cases i <;> norm_num
  have hB : bhattacharyyaCoeff P Q = 2 * √(21 / 256) + 3 / 8 := by
    have hs : √(9 / 64 : ℝ) = 3 / 8 := by
      rw [Real.sqrt_eq_iff_mul_self_eq_of_pos (by norm_num)]
      norm_num
    rw [bhattacharyyaCoeff, hP, hQ]
    norm_num [Fin.sum_univ_succ, hs]
    ring
  have h : √(21 / 256 : ℝ) < 5 / 16 := by
    rw [Real.sqrt_lt (by norm_num) (by norm_num)]
    norm_num
  have he := exp_neg_chernoffInformation_eq_of_swap hP0 hQ0 Fin.revPerm
    (lwiseP0_rev _) (lwiseP1_rev _) (by rw [hB]; positivity)
  unfold lwiseThreshold
  rw [he, hB]
  have h₁ : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  exact div_pos (mul_pos (zero_lt_one.trans h₁) (Real.log_pos h₁))
    (mul_pos (by norm_num) (by linarith only [h]))

private noncomputable def rate (L n r : ℕ) : ℝ≥0 :=
  (lwiseThreshold n L quarter / (4 * ((ringCliques n r L).card + 1))).toNNReal

private lemma rate_subcritical (L n r : ℕ) (ht : 0 < lwiseThreshold n L quarter) :
    lwiseSampleSize (ringCliques n r L) (rate L n r) <
      (1 - 1 / 2) * lwiseThreshold n L quarter := by
  let d : ℝ := (ringCliques n r L).card
  have hd : 0 ≤ d := Nat.cast_nonneg _
  change ((lwiseThreshold n L quarter / (4 * (d + 1))).toNNReal : ℝ) * d < _
  rw [Real.coe_toNNReal _ (by positivity)]
  have hden : 0 < 4 * (d + 1) := by positivity
  rw [div_mul_eq_mul_div, div_lt_iff₀ hden]
  nlinarith

/-- Both test families have nonempty measurement sets and positive rates at five vertices. -/
example : (ringCliques 5 1 2).Nonempty ∧ 0 < rate 2 5 1 ∧
    (ringCliques 5 5 3).Nonempty ∧ 0 < rate 3 5 5 := by
  refine ⟨⟨![0, 1], by decide⟩, ?_, ⟨![0, 1, 2], by decide⟩, ?_⟩
  · exact Real.toNNReal_pos.mpr (div_pos (threshold_pos 5 (by decide)) (by positivity))
  · exact Real.toNNReal_pos.mpr (div_pos (threshold_three_pos 5 (by decide)) (by positivity))

/-- For a cycle sampled at a positive rate, the converse applies to a guess based on which
vertices occur in the observed samples. -/
example :
    Tendsto (fun n => worstCaseError (lwiseLaw (ringCliques n 1 2) (rate 2 n 1) quarter)
      (fun y i => decide (∃ e : ringCliques n 1 2,
        (∃ j, e.1 j = i) ∧ (y e).toList.length ≠ 0))) atTop (𝓝 1) := by
  apply ringCliques_worstCaseError_tendsto_one (L := 2) (by decide)
    (p := quarter) (by norm_num [quarter]) (by norm_num [quarter]) (ε := 1 / 2)
    (by norm_num) (fun _ => 1) (fun n => rate 2 n 1)
  filter_upwards [eventually_ge_atTop 2] with n hn
  exact rate_subcritical 2 n 1 (threshold_pos n hn)

/-- For triples on the complete ring, subcritical positive sampling eventually gives every
estimator worst-case error greater than three quarters. -/
example (ψ : ∀ n : ℕ, (ringCliques n n 3 → SampleList (Fin 3 → Bool)) → Fin n → Bool) :
    ∀ᶠ n in atTop, 3 / 4 < worstCaseError (lwiseLaw (ringCliques n n 3) (rate 3 n n) quarter)
      (ψ n) := by
  have h := ringCliques_worstCaseError_tendsto_one (L := 3) (by decide)
    (p := quarter) (by norm_num [quarter]) (by norm_num [quarter]) (ε := 1 / 2)
    (by norm_num) id (fun n => rate 3 n n)
    (by
      filter_upwards [eventually_ge_atTop 2] with n hn
      exact rate_subcritical 3 n n (threshold_three_pos n hn)) ψ
  exact h.eventually_const_lt (by norm_num)

end DomainsTest.Biology.ComputationalBiology.CommunityRecoveryLocalityRingCliques
