/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.HaplotypeAssemblyCoverage
import MathlibExt.Probability.Distributions.PoissonKernel

/-!
# Tests for optimal coverage of haplotype assembly

Concrete values of every definition of
`Domains.Biology.ComputationalBiology.HaplotypeAssemblyCoverage`, computed by unfolding the
definitions, with discriminating negative cases, and instances of the main theorems.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Real

namespace DomainsTest.Biology.ComputationalBiology.HaplotypeAssemblyCoverage

open Domains.Biology.ComputationalBiology.HaplotypeAssemblyCoverage

/-! ### Pairs, parities and calls -/

private theorem leftSNP_rightSNP : ((leftSNP (n := 4) 1 : Fin 4) : ℕ) = 1 ∧
    ((rightSNP (n := 4) 1 : Fin 4) : ℕ) = 2 := ⟨rfl, rfl⟩

private theorem parity_example :
    parity ![true, true, false, false] = ![false, true, false] := by decide

example : parity ![true, true, false, false] ≠ fun _ => false := by decide

example : parity ![false, false, true, true] = parity ![true, true, false, false] := by decide

private theorem callProb_example : callProb (1 / 10) true true = 9 / 10 ∧
    callProb (1 / 10) true false = 1 / 10 := by
  simp [callProb]
  norm_num

/-! ### The law of one read -/

/-- A read agreeing with the parity of the pair. -/
private theorem readProb_agree :
    readProb (1 / 10) ![false, true, false] ((0 : Fin 2), false, true) = 41 / 200 := by
  simp [readProb, callProb, leftSNP, rightSNP]
  norm_num

/-- A read disagreeing with the parity of the pair. -/
private theorem readProb_disagree :
    readProb (1 / 10) ![false, true, false] ((0 : Fin 2), false, false) = 9 / 200 := by
  simp [readProb, callProb, leftSNP, rightSNP]
  norm_num

private theorem readLaw_example :
    readLaw (1 / 10) ![false, true, false] {((0 : Fin 2), false, true)} =
      ENNReal.ofReal (41 / 200) := by
  rw [readLaw, Measure.sum_smul_dirac_singleton, readProb_agree]

private theorem readRate_example : (readRate 1 3 : ℝ) = 2 * Real.log 3 ∧ readRate (-1) 3 = 0 ∧
    readRate 5 1 = 0 := by
  have h3 : (0 : ℝ) ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  refine ⟨?_, ?_, ?_⟩
  · rw [readRate, Real.coe_toNNReal _ (by norm_num; positivity)]
    norm_num
  · rw [readRate, Real.toNNReal_eq_zero]
    norm_num
    positivity
  · simp [readRate]

/-! ### The law of the read counts -/

/-- With no coverage (`c = 0`) the observation is the zero count vector. -/
private theorem obsLaw_zero_coverage (p : ℝ) (S : Fin 2 → Bool) :
    obsLaw p 0 2 S = Measure.dirac (fun _ _ => 0) := by
  rw [obsLaw, show readRate 0 2 = 0 by simp [readRate], poissonMeasure_zero,
    Measure.dirac_bind (measurable_of_countable _)]
  have hpi : (Measure.pi fun _ : Fin 0 => readLaw p S) = Measure.dirac Fin.elim0 := by
    rw [Measure.pi_of_empty]
    congr 1
  rw [hpi]
  refine (Measure.map_dirac _).trans ?_
  congr 1

/-- With coverage `c = 1` and two SNPs, there are no reads with probability `2⁻¹`. -/
private theorem obsLaw_no_reads (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (S : Fin 2 → Bool) :
    obsLaw p 1 2 S {fun _ _ => 0} = ENNReal.ofReal (1 / 2) := by
  rw [obsLaw, Measure.bind_apply (measurableSet_singleton _)
    (measurable_of_countable _).aemeasurable, lintegral_countable', tsum_eq_single 0]
  · rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _)]
    have hpre : (fun (x : Fin 0 → Read 2) (i : Fin (2 - 1)) (ab : Bool × Bool) =>
        Finset.card {j | x j = (i, ab)}) ⁻¹' {fun _ _ => 0} = Set.univ := by
      ext x
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_univ, iff_true]
      funext i ab
      simp
    have hpr : IsProbabilityMeasure (readLaw p S) :=
      readLaw_isProbabilityMeasure hp0 hp1 le_rfl S
    rw [hpre, measure_univ, one_mul, poissonMeasure_singleton]
    congr 1
    have : ((readRate 1 2 : NNReal) : ℝ) = Real.log 2 := by
      rw [readRate, Real.coe_toNNReal _ (by norm_num; exact Real.log_nonneg (by norm_num))]
      norm_num
    rw [this, Real.exp_neg, Real.exp_log (by norm_num)]
    norm_num
  · intro N hN
    rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _)]
    have hpre : (fun (x : Fin N → Read 2) (i : Fin (2 - 1)) (ab : Bool × Bool) =>
        Finset.card {j | x j = (i, ab)}) ⁻¹' {fun _ _ => 0} = ∅ := by
      ext x
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
      intro hx
      have j : Fin N := ⟨0, Nat.pos_of_ne_zero hN⟩
      have h := congrFun (congrFun hx (x ⟨0, Nat.pos_of_ne_zero hN⟩).1)
        (x ⟨0, Nat.pos_of_ne_zero hN⟩).2
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at h
      exact h (Finset.mem_univ _) rfl
    rw [hpre, measure_empty, zero_mul]

/-- With no reads, a constant assembler succeeds on one haplotype and fails on another. -/
private theorem successProb_zero_coverage (p : ℝ) :
    successProb p 0 2 (fun _ => ![false, false]) ![true, true] = 1 ∧
      successProb p 0 2 (fun _ => ![false, false]) ![false, true] = 0 := by
  constructor
  · rw [successProb, obsLaw_zero_coverage, measureReal_def, Measure.dirac_apply_of_mem]
    · rfl
    · change parity ![false, false] = parity ![true, true]
      decide
  · rw [successProb, obsLaw_zero_coverage, measureReal_def,
      Measure.dirac_apply' _ (Set.to_countable _).measurableSet, Set.indicator_of_notMem]
    · rfl
    · change ¬ parity ![false, false] = parity ![false, true]
      decide

/-- With no reads no assembler reconstructs both `![false, false]` and `![false, true]`. -/
private theorem not_suffices_zero_coverage (p : ℝ) : ¬ Suffices p 0 2 (1 / 2) := by
  rintro ⟨est, hest⟩
  have hdirac : ∀ S : Fin 2 → Bool, successProb p 0 2 est S =
      if parity (est fun _ _ => 0) = parity S then 1 else 0 := by
    intro S
    rw [successProb, obsLaw_zero_coverage, measureReal_def,
      Measure.dirac_apply' _ (Set.to_countable _).measurableSet]
    by_cases h : parity (est fun _ _ => 0) = parity S
    · rw [Set.indicator_of_mem (show (fun _ _ => 0) ∈ {ω | parity (est ω) = parity S} from h)]
      simp [h]
    · rw [Set.indicator_of_notMem (show (fun _ _ => 0) ∉ {ω | parity (est ω) = parity S} from h)]
      simp [h]
  have h1 := hest ![false, false]
  have h2 := hest ![false, true]
  rw [hdirac] at h1 h2
  have hne : parity ![false, false] ≠ parity ![false, true] := by decide
  by_cases h : parity (est fun _ _ => 0) = parity ![false, false]
  · have h2' : parity (est fun _ _ => 0) ≠ parity ![false, true] := fun h' => hne (h.symm.trans h')
    norm_num [h2'] at h2
  · norm_num [h] at h1

/-- With one SNP there are no pairs and no reads. -/
private theorem obsLaw_one_snp (p c : ℝ) (S : Fin 1 → Bool) :
    obsLaw p c 1 S = Measure.dirac (fun _ _ => 0) := by
  rw [obsLaw, show readRate c 1 = 0 by simp [readRate], poissonMeasure_zero,
    Measure.dirac_bind (measurable_of_countable _)]
  have hpi : (Measure.pi fun _ : Fin 0 => readLaw p S) = Measure.dirac Fin.elim0 := by
    rw [Measure.pi_of_empty]
    congr 1
  rw [hpi]
  refine (Measure.map_dirac _).trans ?_
  congr 1

/-- `Suffices` holds trivially for one SNP: there is nothing to phase. -/
private theorem suffices_one_snp (p c : ℝ) {ε : ℝ} (hε : 0 ≤ ε) : Suffices p c 1 ε := by
  refine ⟨fun _ _ => false, fun S => ?_⟩
  rw [successProb, obsLaw_one_snp, measureReal_def, Measure.dirac_apply_of_mem]
  · simp only [ENNReal.toReal_one]
    linarith
  · change parity (fun _ => false) = parity S
    funext i
    exact i.elim0

/-! ### Discriminating single-read values -/

/-- **A single read on two SNPs.** One read covers the pair `0` with calls `(false, true)`;
there are no other reads.

Source: G. M. Kamath, E. Şaşoğlu, D. Tse, *Optimal haplotype assembly from high-throughput
mate-pair reads*, arXiv:1502.01975 (2015), Section III. -/
def oneRead : Observation 2 := fun _ ab => if ab = (false, true) then 1 else 0

private lemma hist_eq_oneRead_iff {N : ℕ} (x : Fin N → Read 2) :
    (fun (i : Fin (2 - 1)) (ab : Bool × Bool) => Finset.card {j | x j = (i, ab)}) = oneRead ↔
      N = 1 ∧ ∀ j, x j = ((0 : Fin 1), false, true) := by
  constructor
  · intro h
    have hN : N = ∑ r : Read 2, Finset.card {j | x j = r} := by
      have := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Fin N)))
        (t := Finset.univ) (f := x) (fun _ _ => Finset.mem_univ _)
      rw [Finset.card_univ, Fintype.card_fin] at this
      exact this
    have hsum : ∑ r : Read 2, Finset.card {j | x j = r} = 1 := by
      rw [Fintype.sum_prod_type]
      simp only [fun i ab => congrFun (congrFun h i) ab]
      decide
    refine ⟨hN.trans hsum, fun j => ?_⟩
    have hj := congrFun (congrFun h (x j).1) (x j).2
    have hpos : 0 < Finset.card {j' | x j' = ((x j).1, (x j).2)} :=
      Finset.card_pos.2 ⟨j, by simp⟩
    rw [hj] at hpos
    simp only [oneRead] at hpos
    split_ifs at hpos with hab
    · exact Prod.ext (Subsingleton.elim (α := Fin 1) _ _) hab
    · omega
  · rintro ⟨rfl, hx⟩
    funext i ab
    have hi : i = 0 := Subsingleton.elim (α := Fin 1) _ _
    subst hi
    simp only [oneRead, hx]
    by_cases hab : ab = (false, true)
    · subst hab
      simp
    · have hne : ¬ ((0 : Fin (2 - 1)), false, true) = ((0 : Fin (2 - 1)), ab) :=
        fun h => hab (congrArg Prod.snd h).symm
      simp [hne, hab]

/-- One read covering the pair with calls `(false, true)` has probability
`exp (-log 2) · log 2 · 41/100`: one Poisson read, of the agreeing type. -/
private theorem obsLaw_oneRead :
    obsLaw (1 / 10) 1 2 ![false, true] {oneRead} = ENNReal.ofReal (Real.log 2 * 41 / 200) := by
  have h2 : (0 : ℝ) ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  rw [obsLaw, Measure.bind_apply (measurableSet_singleton _)
    (measurable_of_countable _).aemeasurable, lintegral_countable', tsum_eq_single 1]
  · rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _)]
    have hpre : (fun (x : Fin 1 → Read 2) (i : Fin (2 - 1)) (ab : Bool × Bool) =>
        Finset.card {j | x j = (i, ab)}) ⁻¹' {oneRead} =
        Set.pi Set.univ fun _ => {((0 : Fin 1), false, true)} := by
      ext x
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_pi, Set.mem_univ,
        true_implies]
      rw [hist_eq_oneRead_iff]
      simp
    rw [hpre, Measure.pi_pi, Fin.prod_univ_one, readLaw, Measure.sum_smul_dirac_singleton,
      poissonMeasure_singleton, ← ENNReal.ofReal_mul (by norm_num [readProb, callProb]; positivity)]
    congr 1
    have hr : ((readRate 1 2 : NNReal) : ℝ) = Real.log 2 := by
      rw [readRate, Real.coe_toNNReal _ (by norm_num; exact h2)]
      norm_num
    rw [hr, Real.exp_neg, Real.exp_log (by norm_num)]
    simp [readProb, callProb, leftSNP, rightSNP]
    norm_num
    ring
  · intro N hN
    rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _)]
    have hpre : (fun (x : Fin N → Read 2) (i : Fin (2 - 1)) (ab : Bool × Bool) =>
        Finset.card {j | x j = (i, ab)}) ⁻¹' {oneRead} = ∅ := by
      ext x
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
      rw [hist_eq_oneRead_iff]
      exact fun h => hN h.1
    rw [hpre, measure_empty, zero_mul]

/-- The same single read under a disagreeing parity pattern `![false, false]` has probability
`exp (-log 2) · log 2 · 9/100`. -/
private theorem obsLaw_oneRead_disagree :
    obsLaw (1 / 10) 1 2 ![false, false] {oneRead} = ENNReal.ofReal (Real.log 2 * 9 / 200) := by
  have h2 : (0 : ℝ) ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  rw [obsLaw, Measure.bind_apply (measurableSet_singleton _)
    (measurable_of_countable _).aemeasurable, lintegral_countable', tsum_eq_single 1]
  · rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _)]
    have hpre : (fun (x : Fin 1 → Read 2) (i : Fin (2 - 1)) (ab : Bool × Bool) =>
        Finset.card {j | x j = (i, ab)}) ⁻¹' {oneRead} =
        Set.pi Set.univ fun _ => {((0 : Fin 1), false, true)} := by
      ext x
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_pi, Set.mem_univ,
        true_implies]
      rw [hist_eq_oneRead_iff]
      simp
    rw [hpre, Measure.pi_pi, Fin.prod_univ_one, readLaw, Measure.sum_smul_dirac_singleton,
      poissonMeasure_singleton, ← ENNReal.ofReal_mul (by norm_num [readProb, callProb]; positivity)]
    congr 1
    have hr : ((readRate 1 2 : NNReal) : ℝ) = Real.log 2 := by
      rw [readRate, Real.coe_toNNReal _ (by norm_num; exact h2)]
      norm_num
    rw [hr, Real.exp_neg, Real.exp_log (by norm_num)]
    simp [readProb, callProb, leftSNP, rightSNP]
    norm_num
    ring
  · intro N hN
    rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _)]
    have hpre : (fun (x : Fin N → Read 2) (i : Fin (2 - 1)) (ab : Bool × Bool) =>
        Finset.card {j | x j = (i, ab)}) ⁻¹' {oneRead} = ∅ := by
      ext x
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
      rw [hist_eq_oneRead_iff]
      exact fun h => hN h.1
    rw [hpre, measure_empty, zero_mul]

/-! ### Divergence and coverage -/

private theorem theta_example : theta (1 / 10) = 9 / 50 ∧ theta (1 / 2) = 1 / 2 ∧ theta 0 = 0 ∧
    theta 1 = 0 := by
  norm_num [theta]

private theorem halfDivergence_half : halfDivergence (1 / 2) = 0 := by
  norm_num [halfDivergence]

private theorem halfDivergence_quarter : halfDivergence (1 / 4) = Real.log (4 / 3) / 2 := by
  rw [halfDivergence, show (1 : ℝ) / 2 / (1 / 4) = 2 by norm_num,
    show (1 : ℝ) / 2 / (1 - 1 / 4) = 2 / 3 by norm_num,
    show (4 : ℝ) / 3 = 2 * (2 / 3) by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  ring

example : halfDivergence (1 / 4) ≠ 0 := by
  rw [halfDivergence_quarter]
  have : 0 < Real.log (4 / 3) := Real.log_pos (by norm_num)
  positivity

private theorem optimalCoverage_zero' : optimalCoverage 0 = 1 := by
  norm_num [optimalCoverage, theta]

private theorem optimalCoverage_quarter : optimalCoverage (1 / 4) = 4 / (4 - √15) := by
  have h : theta (1 / 4) * (1 - theta (1 / 4)) = 15 / 8 ^ 2 := by norm_num [theta]
  have h15 : √15 < 4 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  rw [optimalCoverage, h, Real.sqrt_div' 15 (by positivity), Real.sqrt_sq (by norm_num)]
  have : (4 : ℝ) - √15 ≠ 0 := by linarith
  have h1 : (1 : ℝ) - 2 * (√15 / 8) ≠ 0 := by linarith
  rw [div_eq_div_iff h1 this]
  ring

example : optimalCoverage (1 / 4) ≠ optimalCoverage 0 := by
  rw [optimalCoverage_quarter, optimalCoverage_zero']
  have h15 : 0 < √15 := by positivity
  have h15' : √15 < 4 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  rw [Ne, div_eq_one_iff_eq (by linarith)]
  linarith

/-! ### Per-pair laws -/

private theorem perPairRate_example :
    (perPairRate 2 3 : ℝ) = 2 * Real.log 3 ∧ perPairRate (-1) 3 = 0 := by
  have h3 : (0 : ℝ) ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  refine ⟨?_, ?_⟩
  · rw [perPairRate, Real.coe_toNNReal _ (by positivity)]
    norm_num
  · rw [perPairRate, Real.toNNReal_eq_zero]
    push_cast
    nlinarith

/-- An agreeing read type and a disagreeing read type have different rates. -/
private theorem blockRate_example :
    (blockRate (1 / 4) 1 3 true (false, true) : ℝ) = Real.log 3 * (5 / 16) ∧
      (blockRate (1 / 4) 1 3 true (false, false) : ℝ) = Real.log 3 * (3 / 16) := by
  have h3 : (0 : ℝ) ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  refine ⟨?_, ?_⟩
  · rw [blockRate, perPairRate, NNReal.coe_mul, Real.coe_toNNReal _ (by positivity)]
    norm_num [theta]
  · rw [blockRate, perPairRate, NNReal.coe_mul, Real.coe_toNNReal _ (by positivity)]
    norm_num [theta]

/-- The empty count vector of a pair has mass `exp (-log 3) = 1/3`. -/
private theorem blockLaw_zero_counts :
    blockLaw (1 / 4) 1 3 true {fun _ => 0} = ENNReal.ofReal (1 / 3) := by
  have h3 : (0 : ℝ) ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  rw [blockLaw, Measure.pi_singleton, Fintype.prod_prod_type, Fintype.prod_bool,
    Fintype.prod_bool, Fintype.prod_bool]
  simp only [poissonMeasure_singleton, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one,
    mul_one]
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
  congr 1
  simp only [blockRate, perPairRate, NNReal.coe_mul]
  norm_num [theta]
  rw [show (1 : ℝ) / 3 = Real.exp (-Real.log 3) by
    rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num]
  congr 1
  rw [max_eq_left h3]
  ring

/-- **One agreeing read in a pair.** Under parity `true`, one read with calls `(false, true)`
and no other read has probability `exp (-log 3) · (5/16) log 3`; under parity `false` the same
counts would use the disagreeing rate `(3/16) log 3`. -/
private theorem blockLaw_one_agreeing_read :
    (blockLaw (1 / 4) 1 3 true).real {fun ab => if ab = (false, true) then 1 else 0} =
      Real.log 3 * 5 / 48 := by
  have h3 : (0 : ℝ) ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  have hρ : ∀ ab : Bool × Bool, (blockRate (1 / 4) 1 3 true ab : ℝ) =
      Real.log 3 * (if xor ab.1 ab.2 = true then 5 / 16 else 3 / 16) := by
    intro ab
    rw [blockRate, perPairRate, NNReal.coe_mul, Real.coe_toNNReal _ (by positivity),
      Real.coe_toNNReal _ (by split_ifs <;> norm_num [theta])]
    split_ifs <;> norm_num [theta]
  rw [measureReal_def, blockLaw, Measure.pi_singleton, ENNReal.toReal_prod]
  simp_rw [poissonMeasure_singleton]
  rw [Finset.prod_congr rfl fun ab _ => ENNReal.toReal_ofReal (by positivity),
    Finset.prod_div_distrib, Finset.prod_mul_distrib, ← Real.exp_sum]
  have hsum : ∑ ab : Bool × Bool, -((blockRate (1 / 4) 1 3 true ab : ℝ)) = -Real.log 3 := by
    simp only [hρ, Fintype.sum_prod_type, Fintype.sum_bool]
    norm_num
    ring
  rw [hsum, Real.exp_neg, Real.exp_log (by norm_num)]
  simp only [hρ, Fintype.prod_prod_type, Fintype.prod_bool]
  norm_num
  ring

/-- The empty count vector of a pair of parity `false` also has mass `1/3`. -/
private theorem blockLaw_zero_counts_false :
    blockLaw (1 / 4) 1 3 false {fun _ => 0} = ENNReal.ofReal (1 / 3) := by
  have h3 : (0 : ℝ) ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  rw [blockLaw, Measure.pi_singleton, Fintype.prod_prod_type, Fintype.prod_bool,
    Fintype.prod_bool, Fintype.prod_bool]
  simp only [poissonMeasure_singleton, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one,
    mul_one]
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
  congr 1
  simp only [blockRate, perPairRate, NNReal.coe_mul]
  norm_num [theta]
  rw [show (1 : ℝ) / 3 = Real.exp (-Real.log 3) by
    rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num]
  congr 1
  rw [max_eq_left h3]
  ring

/-- One agreeing read in pair `0` (parity `true`) and none in pair `1` (parity `false`): mass
`(5/48) log 3 · 1/3`; swapping the two parities would give `(3/48) log 3 · 1/3`. -/
private theorem parityLaw_one_read :
    (parityLaw (1 / 4) 1 3 ![true, false]).real
        {![fun ab => if ab = (false, true) then 1 else 0, fun _ => 0]} =
      Real.log 3 * 5 / 48 * (1 / 3) := by
  have h0 : (blockLaw (1 / 4) 1 3 false).real {fun _ => 0} = 1 / 3 := by
    rw [measureReal_def, blockLaw_zero_counts_false, ENNReal.toReal_ofReal (by norm_num)]
  rw [measureReal_def, parityLaw, Measure.pi_singleton, Fin.prod_univ_two, ENNReal.toReal_mul]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  change (blockLaw (1 / 4) 1 3 true).real {fun ab => if ab = (false, true) then 1 else 0} *
    (blockLaw (1 / 4) 1 3 false).real {fun _ => 0} = _
  rw [blockLaw_one_agreeing_read, h0]

/-- Two pairs, both empty: mass `(1/3)²`. -/
private theorem parityLaw_zero_counts :
    parityLaw (1 / 4) 1 3 ![true, false] {fun _ _ => 0} = ENNReal.ofReal (1 / 9) := by
  have hfalse := blockLaw_zero_counts_false
  rw [parityLaw, Measure.pi_singleton, Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  rw [blockLaw_zero_counts, hfalse, ← ENNReal.ofReal_mul (by norm_num)]
  norm_num

/-! ### Majority calls and the assembler -/

/-- **Test counts of one pair.** Three reads call `(true, false)` (parity `true`), one read
calls `(false, false)` (parity `false`).

Source: G. M. Kamath, E. Şaşoğlu, D. Tse, *Optimal haplotype assembly from high-throughput
mate-pair reads*, arXiv:1502.01975 (2015), Section III. -/
def counts : Bool × Bool → ℕ := fun ab =>
  if ab = (true, false) then 3 else if ab = (false, false) then 1 else 0

private theorem parityCount_example :
    parityCount counts true = 3 ∧ parityCount counts false = 1 := by
  decide

private theorem majorityParity_example : majorityParity counts = true ∧
    majorityParity (fun _ => 1) = false ∧ majorityParity (fun ab => if ab.1 then 0 else 2) = false
    := by
  decide

private theorem prefixParity_example :
    prefixParity (n := 3) ![true, false] 0 = false ∧ prefixParity (n := 3) ![true, false] 1 = true ∧
      prefixParity (n := 3) ![true, false] 2 = true := by
  decide

private theorem ofParities_example : ofParities (n := 3) ![true, false] = ![false, true, true] := by
  decide

example : ofParities (n := 3) ![true, false] ≠ ![false, false, true] := by decide

/-- Pair `0` has a `true` majority, pair `1` a `false` majority. -/
private theorem majorityAssembly_example :
    majorityAssembly (n := 3) ![counts, fun _ => 1] = ![false, true, true] := by
  decide

/-! ### The main theorems -/

/-- The noiseless optimal coverage is `1`. -/
private theorem isOptimalCoverage_noiseless : IsOptimalCoverage 0 1 :=
  optimal_coverage_adjacent_snp.2.1

/-- With every call wrong (`p = 1`) the optimal coverage is `1` too. -/
private theorem isOptimalCoverage_all_wrong : IsOptimalCoverage 1 1 :=
  optimal_coverage_adjacent_snp.2.2

/-- Coverage `2` is not the optimal coverage at `p = 1`: coverage `3/2` already suffices. -/
example : ¬ IsOptimalCoverage 1 2 := by
  intro h
  obtain ⟨h1, -⟩ := h (1 / 2) (by norm_num) (by norm_num)
  have h2 := eventually_suffices (p := 1) (c := 2 - 1 / 2) (ε := 1 / 2) zero_le_one le_rfl
    (by norm_num) (by norm_num [theta]) (by norm_num)
  obtain ⟨n, hn⟩ := (h1.and h2).exists
  exact hn.1 hn.2

/-- The formula with `halfDivergence` would be wrong at `p = 1`: Lean's junk value there gives
`e^{-D(θ)} = √2`, not `0`. -/
example : exp (-halfDivergence (theta 1)) = √2 := by
  have h : -halfDivergence (theta 1) = Real.log 2 / 2 := by
    norm_num [halfDivergence, theta]
    rw [one_div, Real.log_inv]
    ring
  rw [h, Real.sqrt_eq_rpow, Real.rpow_def_of_pos (by norm_num)]
  ring_nf

/-- Coverage `2` is not the noiseless optimal coverage: coverage `3/2` already suffices. -/
example : ¬ IsOptimalCoverage 0 2 := by
  intro h
  obtain ⟨h1, -⟩ := h (1 / 2) (by norm_num) (by norm_num)
  have h2 := eventually_suffices (p := 0) (c := 2 - 1 / 2) (ε := 1 / 2) le_rfl zero_le_one
    (by norm_num) (by norm_num [theta]) (by norm_num)
  obtain ⟨n, hn⟩ := (h1.and h2).exists
  exact hn.1 hn.2

/-- At `p = 1/4` the optimal coverage is `4 / (4 - √15)`. -/
private theorem isOptimalCoverage_quarter : IsOptimalCoverage (1 / 4) (4 / (4 - √15)) := by
  rw [← optimalCoverage_quarter]
  exact isOptimalCoverage_optimalCoverage (by norm_num) (by norm_num) (by norm_num)

example : ∀ᶠ n in atTop, ¬ Suffices (1 / 2) 100 n (1 / 2) :=
  not_suffices_half 100 (by norm_num)

private theorem exp_neg_halfDivergence_quarter : Real.exp (-halfDivergence (1 / 4)) = √3 / 2 := by
  rw [exp_neg_halfDivergence (by norm_num) (by norm_num),
    show (1 / 4 : ℝ) * (1 - 1 / 4) = 3 / 4 ^ 2 by norm_num, Real.sqrt_div' 3 (by positivity),
    Real.sqrt_sq (by norm_num)]
  ring

/-- Equal parities: the haplotype or its complement. -/
example : parity ![true, false, true] = parity ![false, true, false] :=
  parity_eq_parity_iff.2 (Or.inr (by decide))

/-- Coverage `1/2` is not the noiseless optimal coverage: coverage `3/4` does not suffice. -/
example : ¬ IsOptimalCoverage 0 (1 / 2) := by
  intro h
  obtain ⟨-, h2⟩ := h (1 / 4) (by norm_num) (by norm_num)
  have h1 := eventually_not_suffices (p := 0) (c := 1 / 2 + 1 / 4) (ε := 1 / 4) le_rfl zero_le_one
    (by norm_num [theta]) (by norm_num)
  obtain ⟨n, hn⟩ := (h1.and h2).exists
  exact hn.1 hn.2

/-- Under parity `false` the read type `(false, true)` disagrees and has rate `(3/16) log 3`. -/
example : (blockRate (1 / 4) 1 3 false (false, true) : ℝ) = Real.log 3 * (3 / 16) := by
  have h3 : (0 : ℝ) ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  rw [blockRate, perPairRate, NNReal.coe_mul, Real.coe_toNNReal _ (by positivity)]
  norm_num [theta]

/-- The calls `(true, true)` report parity `false`. -/
example : parityCount (fun ab => if ab = (true, true) then 1 else 0) false = 1 := by decide

/-- Parities `(true, true)` give the haplotype `(false, true, false)`. -/
example : ofParities (n := 3) ![true, true] = ![false, true, false] := by decide

end DomainsTest.Biology.ComputationalBiology.HaplotypeAssemblyCoverage
