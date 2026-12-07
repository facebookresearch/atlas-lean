/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Omics.TnSeqFitnessNull
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

/-!
# Tests for the lognormal–negative binomial Tn-Seq null

Values of the capped success probability on both sides of `1`; null masses, null laws and lower
tails computed from the definitions at point-mass and two-point mixing laws (gene-to-gene variation)
and with `N = 0` sites; the lognormal correction, including the variance-zero case where it fails;
instances of the hierarchical model with no sites, an uncapped site and a capped site, and one
non-instance; gene p-values; essential calls with a threshold rule that separate the two replicates;
and the detection-limit and family-wise-error theorems on concrete genes.
-/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Finset
open MathlibExt.Probability.Statistics.ExactTests MathlibExt.Probability.Statistics.MultipleTesting
open Domains.Biology.Omics.TnSeqFitnessNull
open scoped NNReal ENNReal

namespace DomainsTest.Biology.Omics.TnSeqFitnessNull

/-! ### The capped success probability -/

example : siteSuccessProb 4 = 1 / 4 := by norm_num [siteSuccessProb]

-- Below `1` the cap gives success probability `1`, not `1 / x`.
example : siteSuccessProb (1 / 2) = 1 := by norm_num [siteSuccessProb]

example : siteSuccessProb 1 = 1 ∧ siteSuccessProb 0 = 1 ∧ siteSuccessProb (-3) = 1 := by
  norm_num [siteSuccessProb]

example : siteSuccessProb 2 ≠ 1 := by norm_num [siteSuccessProb]

/-! ### Null masses and laws -/

-- One TA site, inverse fitness `2`: geometric with `p = 1/2`, mass `1/2` at `0` reads.
theorem nullPMF_dirac_two_one_zero : nullPMF (Measure.dirac 2) 1 0 = 1 / 2 := by
  simp only [nullPMF, integral_dirac]
  rw [negBinomialPMF_natCast_eq_choose]
  norm_num [siteSuccessProb]

-- Two sites, one read, `p = 1/2`: `C(2, 1) (1/2)^2 (1/2) = 1/4`.
example : nullPMF (Measure.dirac 2) 2 1 = 1 / 4 := by
  simp only [nullPMF, integral_dirac]
  rw [negBinomialPMF_natCast_eq_choose]
  norm_num [siteSuccessProb, Nat.choose]

-- Three sites, two reads, `p = 1/4`: `C(4, 2) (1/4)^3 (3/4)^2 = 27/512`.
example : nullPMF (Measure.dirac 4) 3 2 = 27 / 512 := by
  simp only [nullPMF, integral_dirac]
  rw [negBinomialPMF_natCast_eq_choose]
  norm_num [siteSuccessProb, Nat.choose]

-- Inverse fitness `1/2` is capped: no reads with probability `1`, one read with probability `0`.
example : nullPMF (Measure.dirac (1 / 2)) 3 0 = 1 ∧ nullPMF (Measure.dirac (1 / 2)) 3 1 = 0 := by
  simp only [nullPMF, integral_dirac]
  constructor <;> rw [negBinomialPMF_natCast_eq_choose] <;> norm_num [siteSuccessProb]

/-- A two-point mixing law: inverse fitness `2` or `4`, each with probability `1/2`. -/
def twoPoint : Measure ℝ := (2⁻¹ : ℝ≥0∞) • Measure.dirac 2 + (2⁻¹ : ℝ≥0∞) • Measure.dirac 4

instance : IsProbabilityMeasure twoPoint :=
  ⟨by simp [twoPoint, ENNReal.inv_two_add_inv_two]⟩

private theorem integral_twoPoint (f : ℝ → ℝ) :
    ∫ x, f x ∂twoPoint = f 2 / 2 + f 4 / 2 := by
  have hi : ∀ a : ℝ, Integrable f ((2⁻¹ : ℝ≥0∞) • Measure.dirac a) := fun a =>
    (integrable_dirac (by simp)).smul_measure (by simp)
  rw [twoPoint, integral_add_measure (hi 2) (hi 4), integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac]
  simp only [ENNReal.toReal_inv, ENNReal.toReal_ofNat, smul_eq_mul]
  ring

-- Mixture: one site, no reads: `(1/2)(1/2) + (1/2)(1/4) = 3/8`.
example : nullPMF twoPoint 1 0 = 3 / 8 := by
  rw [nullPMF, integral_twoPoint, negBinomialPMF_natCast_eq_choose,
    negBinomialPMF_natCast_eq_choose]
  norm_num [siteSuccessProb]

-- Mixture: one site, one read: `(1/2)(1/4) + (1/2)(3/16) = 7/32`.
example : nullPMF twoPoint 1 1 = 7 / 32 := by
  rw [nullPMF, integral_twoPoint, negBinomialPMF_natCast_eq_choose,
    negBinomialPMF_natCast_eq_choose]
  norm_num [siteSuccessProb]

private theorem nullLaw_real_singleton_eq (ν : Measure ℝ) (N n : ℕ) :
    (nullLaw ν N).real {n} = ENNReal.toReal (ENNReal.ofReal (nullPMF ν N n)) := by
  rw [measureReal_def, nullLaw, Measure.sum_smul_dirac_singleton]

private theorem siteSuccessProb_two : siteSuccessProb 2 = 1 / 2 := by
  norm_num [siteSuccessProb]

private theorem lowerTail_dirac_zero {x q : ℝ} (hx : siteSuccessProb x = q) (hq : 0 ≤ q)
    (N : ℕ) : lowerTail (nullLaw (Measure.dirac x) N) 0 = q ^ N := by
  have hset : {j : ℕ | j ≤ 0} = {0} := by
    ext j
    simp
  rw [lowerTail, hset, nullLaw_real_singleton_eq, nullPMF, integral_dirac,
    negBinomialPMF_natCast_zero, hx, ENNReal.toReal_ofReal (pow_nonneg hq N)]

private theorem lowerTail_dirac_two_zero (N : ℕ) :
    lowerTail (nullLaw (Measure.dirac 2) N) 0 = (1 / 2) ^ N :=
  lowerTail_dirac_zero siteSuccessProb_two (by norm_num) N

private theorem lowerTail_dirac_four_zero (N : ℕ) :
    lowerTail (nullLaw (Measure.dirac 4) N) 0 = (1 / 4) ^ N :=
  lowerTail_dirac_zero (by norm_num [siteSuccessProb]) (by norm_num) N

private theorem lowerTail_dirac_two_one (N : ℕ) :
    lowerTail (nullLaw (Measure.dirac 2) N) 1 = (1 / 2) ^ N + N * (1 / 2) ^ (N + 1) := by
  have hset : {j : ℕ | j ≤ 1} = ↑({0, 1} : Finset ℕ) := by
    ext j
    simp only [Set.mem_ofPred_eq, coe_insert, coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    omega
  rw [lowerTail, hset, ← sum_measureReal_singleton, sum_pair (by norm_num),
    nullLaw_real_singleton_eq, nullLaw_real_singleton_eq, nullPMF, nullPMF, integral_dirac,
    integral_dirac, negBinomialPMF_natCast_eq_choose, negBinomialPMF_natCast_eq_choose,
    siteSuccessProb_two, ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_ofReal (by positivity)]
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · norm_num
  · rw [show 1 + N - 1 = N by omega, Nat.choose_one_right]
    norm_num
    ring

private theorem lowerTail_dirac_one_zero (N : ℕ) :
    lowerTail (nullLaw (Measure.dirac 1) N) 0 = 1 := by
  rw [lowerTail_dirac_zero (by norm_num [siteSuccessProb]) zero_le_one N, one_pow]

-- The null law puts mass `1/2` on `0` reads for one site at inverse fitness `2`.
example : (nullLaw (Measure.dirac 2) 1).real {0} = 1 / 2 := by
  rw [nullLaw_real_singleton_eq, nullPMF_dirac_two_one_zero]
  norm_num

-- Lower tail at `1` read: `1/2 + 1/4 = 3/4`.
example : lowerTail (nullLaw (Measure.dirac 2) 1) 1 = 3 / 4 := by
  rw [lowerTail_dirac_two_one]
  norm_num

-- Lower tail at `0` reads equals the null mass of `0` reads.
example : lowerTail (nullLaw (Measure.dirac 2) 1) 0 = 1 / 2 := by
  have hset : {j : ℕ | j ≤ 0} = {0} := by
    ext j
    simp
  rw [lowerTail, hset, nullLaw_real_singleton_eq, nullPMF_dirac_two_one_zero]
  norm_num

-- The null law is a probability measure, and `N = 0` sites give the point mass at `0`.
example : nullLaw twoPoint 3 Set.univ = 1 := measure_univ

example : (nullLaw (Measure.dirac 5) 0).real {0} = 1 ∧
    (nullLaw (Measure.dirac 5) 0).real {2} = 0 := by
  rw [nullLaw_real_singleton_eq, nullLaw_real_singleton_eq]
  simp only [nullPMF, integral_dirac, Nat.cast_zero, negBinomialPMF_zero_left]
  norm_num

example : nullLaw (Measure.dirac 5) 0 = Measure.dirac 0 := nullLaw_zero_sites _

-- Theorem forms at concrete values.
example : nullPMF (Measure.dirac 3) 2 0 = 1 / 9 := by
  rw [nullPMF_dirac, negBinomialPMF_natCast_zero]
  norm_num [siteSuccessProb]

example : lowerTail (nullLaw (Measure.dirac 2) 1) 1 =
    ∫ x, ∑ k ∈ range (1 + 1), negBinomialPMF ((1 : ℕ) : ℝ) (siteSuccessProb x) k
      ∂Measure.dirac 2 :=
  lowerTail_nullLaw _ 1 1

example : nullPMF (Measure.dirac 2) 3 0 ≤ nullPMF (Measure.dirac 2) 1 0 :=
  antitone_nullPMF_zero _ (by norm_num)

example : 0 < nullPMF twoPoint 7 0 := nullPMF_zero_pos _ 7

example : nullPMF (Measure.dirac 2) 1 0 =
    ∫ x, negBinomialPMF ((1 : ℕ) : ℝ) x⁻¹ 0 ∂Measure.dirac 2 :=
  nullPMF_eq_of_ae_one_le ((ae_dirac_iff (p := fun x : ℝ => 1 ≤ x) measurableSet_Ici).mpr
    (by norm_num)) 1 0

/-! ### The lognormal correction -/

example : 0 < logNormalMeasure 0 1 {x | siteSuccessProb x = 1} :=
  logNormalMeasure_siteSuccessProb_eq_one_pos 0 one_ne_zero

-- With zero log-variance and `μ = 1` the law is the point mass at `exp 1 > 1`: the cap never
-- binds, so the hypothesis `v ≠ 0` cannot be dropped.
private theorem measurableSet_cap : MeasurableSet {x : ℝ | siteSuccessProb x = 1} :=
  measurableSet_eq_fun continuous_siteSuccessProb.measurable measurable_const

example : logNormalMeasure 1 0 {x | siteSuccessProb x = 1} = 0 := by
  rw [logNormalMeasure_zero_var, Measure.dirac_apply' _ measurableSet_cap]
  have h : siteSuccessProb (Real.exp 1) ≠ 1 := by
    rw [siteSuccessProb, Ne, inv_eq_one, max_eq_left (Real.one_lt_exp_iff.mpr one_pos).le]
    exact (Real.one_lt_exp_iff.mpr one_pos).ne'
  simp [h]

-- With `μ = 0` the point mass sits at `exp 0 = 1`, where the cap binds.
example : logNormalMeasure 0 0 {x | siteSuccessProb x = 1} = 1 := by
  rw [logNormalMeasure_zero_var, Measure.dirac_apply' _ measurableSet_cap]
  simp [siteSuccessProb]

/-! ### The hierarchical model -/

-- With no sites, any finite mixing law gives a model on `(ℝ, ν)` with `X = id`.
example (ν : Measure ℝ) [IsFiniteMeasure ν] :
    IsSiteCountModel ν ν id (fun i : Fin 0 => i.elim0) where
  measurable_inverseFitness := measurable_id
  measurable_siteCount := fun i => i.elim0
  measure_eq := by
    intro A hA d
    simp [ofReal_measureReal]

/-- The success probability `1/4` as a point of the unit interval. -/
def quarterProb : unitInterval := ⟨1 / 4, by norm_num, by norm_num⟩

/-- One site with inverse fitness fixed at `4`: a geometric count with `p = 1/4`. -/
theorem oneSiteModel :
    IsSiteCountModel (geometricMeasure quarterProb) (Measure.dirac 4) (fun _ : ℕ => (4 : ℝ))
      (fun _ : Fin 1 => fun ω => ω) where
  measurable_inverseFitness := measurable_const
  measurable_siteCount := fun _ => measurable_id
  measure_eq := by
    intro A hA d
    classical
    rw [restrict_dirac' hA]
    by_cases h4 : (4 : ℝ) ∈ A
    · have hset : {ω : ℕ | (4 : ℝ) ∈ A ∧ ∀ i : Fin 1, ω = d i} = {d 0} := by
        ext ω
        simp [h4, Fin.forall_fin_one]
      rw [hset]
      simp only [h4, ↓reduceIte]
      rw [integral_dirac, geometricMeasure_singleton (by
        simp [quarterProb, ← Subtype.coe_ne_coe])]
      norm_num [siteSuccessProb, quarterProb]
    · simp [h4]

-- The model gives the total the null law and the inverse fitness the mixing law.
example : HasLaw (fun ω : ℕ => ∑ i : Fin 1, (fun _ : Fin 1 => fun ω : ℕ => ω) i ω)
    (nullLaw (Measure.dirac 4) 1) (geometricMeasure quarterProb) :=
  hasLaw_sum_siteCount oneSiteModel

example : HasLaw (fun _ : ℕ => (4 : ℝ)) (Measure.dirac 4) (geometricMeasure quarterProb) :=
  hasLaw_inverseFitness oneSiteModel

-- An inverse fitness below `1` is capped: one site whose count is always `0`.
example : IsSiteCountModel (Measure.dirac 0) (Measure.dirac 2⁻¹) (fun _ : ℕ => (2⁻¹ : ℝ))
    (fun _ : Fin 1 => fun ω => ω) where
  measurable_inverseFitness := measurable_const
  measurable_siteCount := fun _ => measurable_id
  measure_eq := by
    intro A hA d
    classical
    rw [restrict_dirac' hA]
    by_cases hh : (2⁻¹ : ℝ) ∈ A
    · have hset : {ω : ℕ | (2⁻¹ : ℝ) ∈ A ∧ ∀ i : Fin 1, ω = d i} = {d 0} := by
        ext ω
        simp [hh, Fin.forall_fin_one]
      rw [hset]
      simp only [hh, ↓reduceIte]
      rw [integral_dirac, Measure.dirac_apply' _ (measurableSet_singleton _)]
      rcases Nat.eq_zero_or_pos (d 0) with h0 | h0
      · norm_num [siteSuccessProb, h0]
      · have hne : (0 : ℕ) ∉ ({d 0} : Set ℕ) := by simp [h0.ne]
        norm_num [siteSuccessProb, Set.indicator_of_notMem hne, h0.ne']
    · simp [hh]

-- The same counts are not a model for inverse fitness `2`: at `A = univ`, `d = 0` the joint
-- mass would be `1/2`, but `P(count = 0) = 1/4`.
example : ¬ IsSiteCountModel (geometricMeasure quarterProb) (Measure.dirac 2)
    (fun _ : ℕ => (4 : ℝ)) (fun _ : Fin 1 => fun ω => ω) := by
  intro h
  have h0 := h.measure_eq Set.univ MeasurableSet.univ (fun _ => 0)
  have hset : {ω : ℕ | (4 : ℝ) ∈ Set.univ ∧ ∀ i : Fin 1, ω = (fun _ => 0) i} = {0} := by
    ext ω
    simp
  rw [hset, geometricMeasure_singleton (by simp [quarterProb, ← Subtype.coe_ne_coe]),
    Measure.restrict_univ, integral_dirac] at h0
  norm_num [siteSuccessProb, quarterProb] at h0

/-! ### Gene p-values and essential calls -/

-- Two genes with `3` and `1` sites and no reads: p-values `1/8` and `1/2`.
example : genePValues (Measure.dirac 2) ![3, 1] ![0, 0] = ![1 / 8, 1 / 2] := by
  funext g
  fin_cases g <;> norm_num [genePValues, lowerTail_dirac_two_zero]

-- One read changes the p-value: `lowerTail` at `n g`, not `n g + 1` or an upper tail.
example : genePValues (Measure.dirac 2) ![1] ![1] 0 = 3 / 4 := by
  norm_num [genePValues, lowerTail_dirac_two_one]

/-- An uncorrected threshold rule: reject every gene with p-value at most `α`. -/
def thresholdRule {m : ℕ} (α : ℝ) (p : Fin m → ℝ) : Finset (Fin m) := univ.filter (p · ≤ α)

-- Gene `0` (p-value `1/8` in both replicates) is called at `α = 1/4`; gene `1` (`1/2`) is not.
example : essentialCalls thresholdRule (1 / 4) (Measure.dirac 2) (Measure.dirac 2) ![3, 1]
    ![0, 0] ![0, 0] = {0} := by
  ext g
  fin_cases g <;> norm_num [essentialCalls, thresholdRule, genePValues, lowerTail_dirac_two_zero]

-- A call needs both replicates: with `1` read in the second replicate gene `0` has p-value
-- `C(3,1)/16 + 1/8 = 5/16 > 1/4` there, so no gene is called.
example : essentialCalls thresholdRule (1 / 4) (Measure.dirac 2) (Measure.dirac 2) ![3, 1]
    ![0, 0] ![1, 0] = ∅ := by
  ext g
  fin_cases g <;> norm_num [essentialCalls, thresholdRule, genePValues, lowerTail_dirac_two_zero,
    lowerTail_dirac_two_one]

-- The same with the reads swapped between the replicates: still no call.
example : essentialCalls thresholdRule (1 / 4) (Measure.dirac 2) (Measure.dirac 2) ![3, 1]
    ![1, 0] ![0, 0] = ∅ := by
  ext g
  fin_cases g <;> norm_num [essentialCalls, thresholdRule, genePValues, lowerTail_dirac_two_zero,
    lowerTail_dirac_two_one]

-- Each replicate is tested at the same level with its own law: with inverse fitness `4` in the
-- second replicate gene `1` has p-values `1/2` and `1/4`, so only gene `0` is called.
example : essentialCalls thresholdRule (1 / 4) (Measure.dirac 2) (Measure.dirac 4) ![3, 1]
    ![0, 0] ![0, 0] = {0} := by
  ext g
  fin_cases g <;> norm_num [essentialCalls, thresholdRule, genePValues, lowerTail_dirac_two_zero,
    lowerTail_dirac_four_zero]

-- The second replicate uses its own mixing law: with inverse fitness `1` there every p-value at
-- zero reads is `1`, so no gene is called.
example : essentialCalls thresholdRule (1 / 4) (Measure.dirac 2) (Measure.dirac 1) ![3, 1]
    ![0, 0] ![0, 0] = ∅ := by
  ext g
  fin_cases g <;> norm_num [essentialCalls, thresholdRule, genePValues, lowerTail_dirac_two_zero,
    lowerTail_dirac_one_zero]

-- A p-value equal to the level is called: two sites and no reads give `1/4` in both replicates.
example : essentialCalls thresholdRule (1 / 4) (Measure.dirac 2) (Measure.dirac 2) ![2] ![0]
    ![0] = {0} := by
  ext g
  fin_cases g
  norm_num [essentialCalls, thresholdRule, genePValues, lowerTail_dirac_two_zero]

-- Each replicate's law goes with its own read totals: inverse fitness `4` with no reads gives `1/4`
-- and inverse fitness `2` with one read gives `3/4`, so nothing is called at `1/2`; pairing each
-- law with the other replicate's totals would give `7/16` and `1/2`, and a call.
example : essentialCalls thresholdRule (1 / 2) (Measure.dirac 4) (Measure.dirac 2) ![1] ![0]
    ![1] = ∅ := by
  ext g
  fin_cases g
  norm_num [essentialCalls, thresholdRule, genePValues, lowerTail_dirac_four_zero,
    lowerTail_dirac_two_one]

-- A gene with one site at inverse fitness `2` has floor `1/2`, so it is never called at `0.05`.
example (ν₂ : Measure ℝ) (n₁ n₂ : Fin 2 → ℕ) :
    (1 : Fin 2) ∉ essentialCalls holmRejections 0.05 (Measure.dirac 2) ν₂ ![3, 1] n₁ n₂ := by
  refine notMem_essentialCalls_holmRejections _ _ _ _ _ (by norm_num) ?_
  change 0.05 < nullPMF (Measure.dirac 2) 1 0
  rw [nullPMF_dirac_two_one_zero]
  norm_num

example (ν₂ : Measure ℝ) (n₁ n₂ : Fin 2 → ℕ) :
    (1 : Fin 2) ∉ essentialCalls bhRejections 0.05 (Measure.dirac 2) ν₂ ![3, 1] n₁ n₂ := by
  refine notMem_essentialCalls_bhRejections _ _ _ _ _ (by norm_num) ?_
  change 0.05 < nullPMF (Measure.dirac 2) 1 0
  rw [nullPMF_dirac_two_one_zero]
  norm_num

-- Family-wise error on a concrete null gene: the read total is drawn from its null law.
example (α : ℝ) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) :
    nullLaw (Measure.dirac 2) 1 {ω | (essentialCalls holmRejections α (Measure.dirac 2)
      (Measure.dirac 2) ![1] (fun _ => ω) (fun _ => ω) ∩ univ).Nonempty} ≤ ENNReal.ofReal α :=
  measure_essentialCalls_holmRejections_inter_nonempty_le _ _ _ ![1] (fun _ ω => ω)
    (fun _ ω => ω) univ (fun g _ => by
      fin_cases g
      exact ⟨measurable_id.aemeasurable, Measure.map_id⟩) hα₀ hα₁

end DomainsTest.Biology.Omics.TnSeqFitnessNull
