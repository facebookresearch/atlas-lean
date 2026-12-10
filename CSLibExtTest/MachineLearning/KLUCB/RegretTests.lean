/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.MachineLearning.KLUCB.Regret
import all CSLibExtTest.MachineLearning.KLUCB.LaiRobbinsTests
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Regret of Bernoulli KL-UCB: tests

On the A/B instance, whose arms convert with probabilities `1/4` and `3/4`, the binary relative
entropy is `d(1/4, 3/4) = log 3 / 2`. KL-UCB pulls the inferior arm about `(2 / log 3) log n`
times, its regret grows like `log n / log 3`, and its expected pull count of the inferior arm is
at most `2 (log n + 3 log (log n)) + C` at every horizon `n ≥ 3`, a slope `2 > 2 / log 3`.

KL-UCB is consistent over the interior Bernoulli class, so the Lai–Robbins lower bounds apply to
it on the A/B instance. Its logarithmic pull counts on every interior instance also give its
consistency and both limits through the generic results of
`CSLibExt.MachineLearning.KLUCB.LaiRobbins`. The upper limits of the source's Theorems 1 and 2
follow from the limits. With a third arm tied with the best one, the limits are unchanged.
-/

namespace CSLibExtTest.MachineLearning.KLUCB.Regret

open MeasureTheory Filter Finset Topology Asymptotics
open scoped ENNReal
open Cslib.MachineLearning.Bandit Cslib.MachineLearning.KLUCB
open MathlibExt.InformationTheory (binaryRelativeEntropy binaryRelativeEntropy_eq_ofReal)
open CSLibExtTest.MachineLearning.KLUCB.LaiRobbins (quarter)

/-! ### Constants -/

/-- The success probability `3/4`. -/
noncomputable def threeQuarters : unitInterval := ⟨3 / 4, by norm_num, by norm_num⟩

theorem quarter_lt_threeQuarters : quarter < threeQuarters :=
  show (1 / 4 : ℝ) < 3 / 4 by norm_num

theorem one_lt_log_three : 1 < Real.log 3 := by
  rw [Real.lt_log_iff_exp_lt (by norm_num)]
  linarith [Real.exp_one_lt_d9]

theorem log_three_lt_two : Real.log 3 < 2 := by
  have h := Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 3) (by norm_num)
  linarith

theorem log_three_pos : 0 < Real.log 3 := zero_lt_one.trans one_lt_log_three

/-- `d(1/4, 3/4) = log 3 / 2`, in `[0, ∞]`. -/
theorem binaryRelativeEntropy_quarter_threeQuarters :
    binaryRelativeEntropy quarter threeQuarters = ENNReal.ofReal (Real.log 3 / 2) := by
  have h0 : threeQuarters ≠ 0 := fun h ↦ by
    have := congrArg Subtype.val h
    norm_num [threeQuarters] at this
  have h1 : threeQuarters ≠ 1 := fun h ↦ by
    have := congrArg Subtype.val h
    norm_num [threeQuarters] at this
  rw [binaryRelativeEntropy_eq_ofReal _ _ (fun h ↦ (h0 h).elim) (fun h ↦ (h1 h).elim)]
  congr 1
  change (1 / 4 : ℝ) * Real.log ((1 / 4) / (3 / 4)) +
    (1 - 1 / 4) * Real.log ((1 - 1 / 4) / (1 - 3 / 4)) = _
  rw [show (1 / 4 : ℝ) / (3 / 4) = 3⁻¹ by norm_num,
    show (1 - 1 / 4 : ℝ) / (1 - 3 / 4) = 3 by norm_num, Real.log_inv]
  ring

theorem toReal_binaryRelativeEntropy_quarter_threeQuarters :
    (binaryRelativeEntropy quarter threeQuarters).toReal = Real.log 3 / 2 := by
  rw [binaryRelativeEntropy_quarter_threeQuarters,
    ENNReal.toReal_ofReal (div_nonneg log_three_pos.le zero_le_two)]

/-! ### The A/B instance -/

/-- The A/B instance: arm `0` converts with probability `1/4` and arm `1` with
probability `3/4`. -/
noncomputable def ab : Fin 2 → unitInterval := ![quarter, threeQuarters]

theorem ab_mem (i : Fin 2) : ab i ∈ Set.Ioo 0 1 := by
  fin_cases i
  · exact ⟨show (0 : ℝ) < 1 / 4 by norm_num, show (1 / 4 : ℝ) < 1 by norm_num⟩
  · exact ⟨show (0 : ℝ) < 3 / 4 by norm_num, show (3 / 4 : ℝ) < 1 by norm_num⟩

theorem maxProb_ab : maxProb ab = threeQuarters := by
  refine le_antisymm (sup'_le _ _ fun i _ ↦ ?_) (le_maxProb ab 1)
  fin_cases i
  · exact quarter_lt_threeQuarters.le
  · exact le_rfl

theorem ab_zero_lt : ab 0 < maxProb ab := by
  rw [maxProb_ab]
  exact quarter_lt_threeQuarters

/-- The Lai–Robbins pull-count constant of the inferior arm: `1 / d(1/4, 3/4) = 2 / log 3`. -/
theorem inv_toReal_binaryRelativeEntropy_ab :
    (binaryRelativeEntropy (ab 0) (maxProb ab)).toReal⁻¹ = 2 / Real.log 3 := by
  rw [maxProb_ab]
  change (binaryRelativeEntropy quarter threeQuarters).toReal⁻¹ = _
  rw [toReal_binaryRelativeEntropy_quarter_threeQuarters, inv_div]

theorem filter_ab : univ.filter (fun i ↦ ab i < maxProb ab) = {0} := by
  ext i
  rw [mem_filter, Finset.mem_singleton, maxProb_ab]
  fin_cases i
  · exact ⟨fun _ ↦ rfl, fun _ ↦ ⟨mem_univ _, quarter_lt_threeQuarters⟩⟩
  · simp [ab]

/-- The Lai–Robbins regret constant: `(3/4 - 1/4) / d(1/4, 3/4) = 1 / log 3`. -/
theorem regretConstant_ab : ∑ i ∈ univ.filter (fun i ↦ ab i < maxProb ab),
    ((maxProb ab : ℝ) - ab i) / (binaryRelativeEntropy (ab i) (maxProb ab)).toReal =
      1 / Real.log 3 := by
  rw [filter_ab, sum_singleton, maxProb_ab]
  change ((3 / 4 : ℝ) - 1 / 4) / (binaryRelativeEntropy quarter threeQuarters).toReal = _
  rw [toReal_binaryRelativeEntropy_quarter_threeQuarters]
  ring

/-! ### `klucb_asymptoticallyOptimal` on the A/B instance -/

/-- **Inferior-arm allocation** (`klucb_asymptoticallyOptimal`, second component): KL-UCB pulls
the arm of success probability `1/4` about `(2 / log 3) log n` times. -/
theorem tendsto_pullCount_ab : Tendsto (fun n : ℕ ↦
    (∫ h, (pullCount 0 h : ℝ) ∂canonicalLaw (bernoulliBandit ab) klucb n) / Real.log n) atTop
    (𝓝 (2 / Real.log 3)) := by
  rw [← inv_toReal_binaryRelativeEntropy_ab]
  exact (klucb_asymptoticallyOptimal ab_mem).2.1 0 ab_zero_lt

/-- **Regret** (`klucb_asymptoticallyOptimal`, third component): on the A/B instance
`R_n / log n → 1 / log 3`. -/
theorem tendsto_regret_ab : Tendsto (fun n : ℕ ↦
    regret (bernoulliBandit ab) klucb n / Real.log n) atTop (𝓝 (1 / Real.log 3)) := by
  rw [← regretConstant_ab]
  exact (klucb_asymptoticallyOptimal ab_mem).2.2

/-- **Consistency** (`klucb_asymptoticallyOptimal`, first component): KL-UCB is consistent over
the interior Bernoulli class of two-armed bandits. -/
theorem klucb_consistent : IsConsistent (fun _ ↦ bernoulliClass) (klucb (k := 2)) :=
  (klucb_asymptoticallyOptimal ab_mem).1

/-- Consistency used on the A/B instance: the regret of KL-UCB is `o(√n)`. -/
example : (fun n : ℕ ↦ regret (bernoulliBandit ab) klucb n) =o[atTop]
    fun n ↦ (n : ℝ) ^ (1 / 2 : ℝ) :=
  klucb_consistent (bernoulliBandit ab) (fun i ↦ ⟨ab i, ab_mem i, rfl⟩) _ (by norm_num)

/-- **Theorem 2 of the source, upper-limit form** on the A/B instance:
`limsup 𝔼[N_0(n)] / log n ≤ 2 / log 3`. -/
example : limsup (fun n : ℕ ↦
    (∫ h, (pullCount 0 h : ℝ) ∂canonicalLaw (bernoulliBandit ab) klucb n) / Real.log n) atTop ≤
      2 / Real.log 3 :=
  tendsto_pullCount_ab.limsup_eq.le

/-- **Theorem 1 of the source, upper-limit form** on the A/B instance:
`limsup R_n / log n ≤ 1 / log 3`. -/
example : limsup (fun n : ℕ ↦ regret (bernoulliBandit ab) klucb n / Real.log n) atTop ≤
    1 / Real.log 3 :=
  tendsto_regret_ab.limsup_eq.le

/-- **Theorems 1 and 2 of the source, upper-limit forms**, on every interior instance and every
suboptimal arm. -/
example {k : ℕ} [NeZero k] {p : Fin k → unitInterval} (hp : ∀ i, p i ∈ Set.Ioo 0 1) {i : Fin k}
    (hi : p i < maxProb p) :
    limsup (fun n : ℕ ↦
      (∫ h, (pullCount i h : ℝ) ∂canonicalLaw (bernoulliBandit p) klucb n) / Real.log n) atTop ≤
        (binaryRelativeEntropy (p i) (maxProb p)).toReal⁻¹ ∧
    limsup (fun n : ℕ ↦ regret (bernoulliBandit p) klucb n / Real.log n) atTop ≤
      ∑ j ∈ univ.filter (fun j ↦ p j < maxProb p),
        ((maxProb p : ℝ) - p j) / (binaryRelativeEntropy (p j) (maxProb p)).toReal :=
  ⟨((klucb_asymptoticallyOptimal hp).2.1 i hi).limsup_eq.le,
    (klucb_asymptoticallyOptimal hp).2.2.limsup_eq.le⟩

/-! ### `exists_integral_pullCount_klucb_le_budget` -/

/-- **Finite-horizon envelope** (`exists_integral_pullCount_klucb_le_budget`) on the A/B instance
with slope `2`, which exceeds `2 / log 3` because `log 3 > 1`. -/
example : ∃ C : ℝ, ∀ n : ℕ, 3 ≤ n →
    (∫ h, (pullCount 0 h : ℝ) ∂canonicalLaw (bernoulliBandit ab) klucb n) ≤
      2 * (Real.log n + 3 * Real.log (Real.log n)) + C :=
  exists_integral_pullCount_klucb_le_budget ab ab_mem ab_zero_lt (v := 2) (by
    rw [inv_toReal_binaryRelativeEntropy_ab, div_lt_iff₀ log_three_pos]
    linarith [one_lt_log_three])

/-- Logarithmic pull counts of KL-UCB on every interior instance, from the finite-horizon envelope
(`exists_integral_pullCount_klucb_le_budget`) and `budget n / log n → 1`
(`tendsto_budget_div_log`). -/
theorem klucb_eventually_le {k : ℕ} [NeZero k] (p : Fin k → unitInterval)
    (hp : ∀ i, p i ∈ Set.Ioo 0 1) (i : Fin k) (hi : p i < maxProb p) (c : ℝ)
    (hc : (binaryRelativeEntropy (p i) (maxProb p)).toReal⁻¹ < c) :
    ∀ᶠ n : ℕ in atTop,
      ∫ h, (pullCount i h : ℝ) ∂canonicalLaw (bernoulliBandit p) klucb n ≤ c * Real.log n := by
  obtain ⟨v, hv, hvc⟩ := exists_between hc
  obtain ⟨C, hC⟩ := exists_integral_pullCount_klucb_le_budget p hp hi hv
  have hl : Tendsto (fun n : ℕ ↦ Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have ht : Tendsto (fun n : ℕ ↦ v * (budget n / Real.log n) + C / Real.log n) atTop
      (𝓝 (v * 1 + 0)) :=
    (tendsto_budget_div_log.const_mul v).add (tendsto_const_nhds.div_atTop hl)
  rw [mul_one, add_zero] at ht
  filter_upwards [ht.eventually (Iio_mem_nhds hvc), eventually_ge_atTop 3] with n hn hn3
  have hL : 0 < Real.log n := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  calc (∫ h, (pullCount i h : ℝ) ∂canonicalLaw (bernoulliBandit p) klucb n)
      ≤ v * budget n + C := hC n hn3
    _ = (v * (budget n / Real.log n) + C / Real.log n) * Real.log n := by
      rw [add_mul, mul_assoc, div_mul_cancel₀ _ hL.ne', div_mul_cancel₀ _ hL.ne']
    _ ≤ c * Real.log n := mul_le_mul_of_nonneg_right (le_of_lt hn) hL.le

/-- The logarithmic pull count at the positive-gap arm of the A/B instance: eventually
`𝔼[N_0(n)] ≤ 2 log n`, as `2 > 2 / log 3`. -/
example : ∀ᶠ n : ℕ in atTop,
    ∫ h, (pullCount 0 h : ℝ) ∂canonicalLaw (bernoulliBandit ab) klucb n ≤ 2 * Real.log n :=
  klucb_eventually_le ab ab_mem 0 ab_zero_lt 2 (by
    rw [inv_toReal_binaryRelativeEntropy_ab, div_lt_iff₀ log_three_pos]
    linarith [one_lt_log_three])

/-! ### The results of `CSLibExt.MachineLearning.KLUCB.LaiRobbins` for KL-UCB -/

/-- **Consistency from logarithmic pull counts** (`isConsistent_of_eventually_le`), with the
pull counts of KL-UCB on every interior two-armed instance, positive gaps included. -/
example : IsConsistent (fun _ ↦ bernoulliClass) (klucb (k := 2)) :=
  isConsistent_of_eventually_le fun p hp i hi ↦ ⟨_, klucb_eventually_le p hp i hi _ (lt_add_one _)⟩

/-- **Limits from sharp pull counts** (`tendsto_div_log_of_eventually_le`), with the pull counts
of KL-UCB on every interior two-armed instance, evaluated on the A/B instance: consistency,
`𝔼[N_0(n)] / log n → 2 / log 3` and `R_n / log n → 1 / log 3`. -/
example : IsConsistent (fun _ ↦ bernoulliClass) (klucb (k := 2)) ∧
    Tendsto (fun n : ℕ ↦
      (∫ h, (pullCount 0 h : ℝ) ∂canonicalLaw (bernoulliBandit ab) klucb n) / Real.log n) atTop
      (𝓝 (2 / Real.log 3)) ∧
    Tendsto (fun n : ℕ ↦ regret (bernoulliBandit ab) klucb n / Real.log n) atTop
      (𝓝 (1 / Real.log 3)) := by
  obtain ⟨hc, hT, hR⟩ := tendsto_div_log_of_eventually_le (π := klucb)
    (fun p hp i hi c hc ↦ klucb_eventually_le p hp i hi c hc) ab_mem
  refine ⟨hc, ?_, ?_⟩
  · rw [← inv_toReal_binaryRelativeEntropy_ab]
    exact hT 0 ab_zero_lt
  · rw [← regretConstant_ab]
    exact hR

/-- **Lai–Robbins lower limits** (`le_liminf_div_log_of_isConsistent`) for the consistent policy
KL-UCB on the A/B instance, in `[0, ∞]`: `liminf 𝔼[N_0(n)] / log n ≥ 2 / log 3` and
`liminf R_n / log n ≥ 1 / log 3`. -/
example :
    ENNReal.ofReal (2 / Real.log 3) ≤
      liminf (fun n : ℕ ↦
        (∫⁻ h, (pullCount 0 h : ℝ≥0∞) ∂canonicalLaw (bernoulliBandit ab) klucb n) /
          ENNReal.ofReal (Real.log n)) atTop ∧
    ENNReal.ofReal (1 / Real.log 3) ≤
      liminf (fun n : ℕ ↦ ENNReal.ofReal (regret (bernoulliBandit ab) klucb n) /
        ENNReal.ofReal (Real.log n)) atTop := by
  obtain ⟨hT, hR⟩ := le_liminf_div_log_of_isConsistent klucb_consistent ab_mem
  have hd : (0 : ℝ) < Real.log 3 / 2 := div_pos log_three_pos two_pos
  refine ⟨?_, ?_⟩
  · convert hT 0 ab_zero_lt using 1
    rw [maxProb_ab]
    change _ = (binaryRelativeEntropy quarter threeQuarters)⁻¹
    rw [binaryRelativeEntropy_quarter_threeQuarters, ← ENNReal.ofReal_inv_of_pos hd, inv_div]
  · convert hR using 1
    rw [filter_ab, sum_singleton, maxProb_ab]
    change _ = ENNReal.ofReal ((3 / 4 : ℝ) - 1 / 4) / binaryRelativeEntropy quarter threeQuarters
    rw [binaryRelativeEntropy_quarter_threeQuarters, ← ENNReal.ofReal_div_of_pos hd]
    congr 1
    ring

/-- **Eventual Lai–Robbins bounds** (`eventually_le_of_isConsistent`) for the consistent policy
KL-UCB on the A/B instance: eventually `log n ≤ 𝔼[N_0(n)]`, as `1 < 2 / log 3`, and
`(1/2) log n ≤ R_n`, as `1/2 < 1 / log 3`. -/
example :
    (∀ᶠ n : ℕ in atTop,
      Real.log n ≤ ∫ h, (pullCount 0 h : ℝ) ∂canonicalLaw (bernoulliBandit ab) klucb n) ∧
    ∀ᶠ n : ℕ in atTop, 1 / 2 * Real.log n ≤ regret (bernoulliBandit ab) klucb n := by
  obtain ⟨hT, hR⟩ := eventually_le_of_isConsistent klucb_consistent ab_mem
  refine ⟨(hT 0 ab_zero_lt 1 ?_).mono fun n hn ↦ by simpa only [one_mul] using hn,
    hR (1 / 2) ?_⟩
  · rw [inv_toReal_binaryRelativeEntropy_ab, lt_div_iff₀ log_three_pos, one_mul]
    exact log_three_lt_two
  · rw [regretConstant_ab, lt_div_iff₀ log_three_pos]
    linarith [log_three_lt_two]

/-! ### A third arm tied with the best one -/

/-- Three arms with success probabilities `1/4`, `3/4` and `3/4`. -/
noncomputable def tri : Fin 3 → unitInterval := ![quarter, threeQuarters, threeQuarters]

theorem tri_mem (i : Fin 3) : tri i ∈ Set.Ioo 0 1 := by
  fin_cases i
  · exact ⟨show (0 : ℝ) < 1 / 4 by norm_num, show (1 / 4 : ℝ) < 1 by norm_num⟩
  · exact ⟨show (0 : ℝ) < 3 / 4 by norm_num, show (3 / 4 : ℝ) < 1 by norm_num⟩
  · exact ⟨show (0 : ℝ) < 3 / 4 by norm_num, show (3 / 4 : ℝ) < 1 by norm_num⟩

theorem maxProb_tri : maxProb tri = threeQuarters := by
  refine le_antisymm (sup'_le _ _ fun i _ ↦ ?_) (le_maxProb tri 1)
  fin_cases i
  · exact quarter_lt_threeQuarters.le
  · exact le_rfl
  · exact le_rfl

theorem filter_tri : univ.filter (fun i ↦ tri i < maxProb tri) = {0} := by
  ext i
  rw [mem_filter, Finset.mem_singleton, maxProb_tri]
  fin_cases i
  · exact ⟨fun _ ↦ rfl, fun _ ↦ ⟨mem_univ _, quarter_lt_threeQuarters⟩⟩
  · simp [tri]
  · simp [tri]

/-- **Tied optimal arms** (`klucb_asymptoticallyOptimal`): the two arms of success probability
`3/4` are not suboptimal; KL-UCB pulls the arm of success probability `1/4` about
`(2 / log 3) log n` times, and its regret still grows like `log n / log 3`. -/
example : ¬ tri 1 < maxProb tri ∧ ¬ tri 2 < maxProb tri ∧
    Tendsto (fun n : ℕ ↦
      (∫ h, (pullCount 0 h : ℝ) ∂canonicalLaw (bernoulliBandit tri) klucb n) / Real.log n) atTop
      (𝓝 (2 / Real.log 3)) ∧
    Tendsto (fun n : ℕ ↦ regret (bernoulliBandit tri) klucb n / Real.log n) atTop
      (𝓝 (1 / Real.log 3)) := by
  have h0 : tri 0 < maxProb tri := by
    rw [maxProb_tri]
    exact quarter_lt_threeQuarters
  obtain ⟨-, hT, hR⟩ := klucb_asymptoticallyOptimal tri_mem
  refine ⟨by rw [maxProb_tri]; exact lt_irrefl threeQuarters,
    by rw [maxProb_tri]; exact lt_irrefl threeQuarters, ?_, ?_⟩
  · have h := hT 0 h0
    rw [maxProb_tri] at h
    change Tendsto _ _ (𝓝 (binaryRelativeEntropy quarter threeQuarters).toReal⁻¹) at h
    rwa [toReal_binaryRelativeEntropy_quarter_threeQuarters, inv_div] at h
  · rw [filter_tri, sum_singleton, maxProb_tri] at hR
    change Tendsto _ _
      (𝓝 (((3 / 4 : ℝ) - 1 / 4) / (binaryRelativeEntropy quarter threeQuarters).toReal)) at hR
    rw [toReal_binaryRelativeEntropy_quarter_threeQuarters] at hR
    convert hR using 2
    ring

end CSLibExtTest.MachineLearning.KLUCB.Regret
