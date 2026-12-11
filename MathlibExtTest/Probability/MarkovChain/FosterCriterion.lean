/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.MarkovChain.FosterCriterion
import Mathlib.Probability.Distributions.Geometric

/-! # Recurrence when the Lyapunov expectation at the exceptional state is infinite -/

open MeasureTheory ProbabilityTheory MarkovChainRecurrence Set
open scoped ENNReal NNReal

private noncomputable def half : unitInterval := ⟨1 / 2, by constructor <;> norm_num⟩
private lemma half_ne_zero : half ≠ 0 := by
  intro h; have := congrArg Subtype.val h; norm_num [half] at this

-- From a positive height count down deterministically; at zero draw a fresh geometric height.
private noncomputable def countdown : Kernel ℕ ℕ :=
  ⟨fun n ↦ if n = 0 then geometricMeasure half else Measure.dirac (n - 1), measurable_of_countable _⟩

private lemma row_zero : countdown 0 = geometricMeasure half := by simp [countdown]
private lemma row_succ (n : ℕ) : countdown (n + 1) = Measure.dirac n := by simp [countdown]

private noncomputable instance : IsMarkovKernel countdown := by
  constructor; intro n; cases n <;> simp only [row_zero, row_succ] <;> infer_instance

private lemma reachable (n y : ℕ) : 0 < (countdown ^ (n + 1)) n {y} := by
  induction n with
  | zero =>
    rw [zero_add, pow_one, row_zero, geometricMeasure_singleton half_ne_zero]
    apply ENNReal.ofReal_pos.mpr; change 0 < (1 - 1 / 2 : ℝ) ^ y * (1 / 2); positivity
  | succ n ih =>
    rw [Kernel.pow_add, pow_one, Kernel.comp_apply' _ _ _ (measurableSet_singleton y),
      row_succ, lintegral_dirac']; exact ih
    exact measurable_of_countable _

private noncomputable abbrev V (n : ℕ) := (2 : ℝ≥0) ^ n

example : IsRecurrent countdown ∧ stepMean countdown V 0 = ∞ := by
  classical
  constructor
  · refine foster_recurrent countdown ?_ {0} V ?_ ?_
    · constructor; intro A _ hA n
      obtain ⟨y, hy⟩ := nonempty_of_measure_ne_zero hA.ne'
      exact ⟨n + 1, (reachable n y).trans_le (measure_mono (singleton_subset_iff.mpr hy))⟩
    · intro n hn; cases n with
      | zero => simp at hn
      | succ n =>
        rw [stepMean_eq_tsum, row_succ]
        simp_rw [Measure.dirac_apply' _ (measurableSet_singleton _), Set.indicator_apply,
          Set.mem_singleton_iff, Pi.one_apply, ite_mul, one_mul, zero_mul]
        simp [V, pow_succ]
        calc (2 : ℝ≥0∞) ^ n = 2 ^ n * 1 := (mul_one _).symm
             _ ≤ 2 ^ n * 2 := by gcongr; norm_num
    · intro r _; obtain ⟨N, hN⟩ := exists_nat_ge r
      apply (finite_Iic N).subset; intro n hn
      have h₁ : (n : ℝ≥0) ≤ 2 ^ n := by exact_mod_cast (Nat.lt_two_pow_self (n := n)).le
      exact_mod_cast h₁.trans (hn.trans hN)
  · rw [stepMean_eq_tsum]; have term (n : ℕ) : countdown 0 {n} * (V n : ℝ≥0∞) =
        ENNReal.ofReal (1 / 2) := by
      rw [row_zero, geometricMeasure_singleton half_ne_zero, ← ENNReal.ofReal_coe_nnreal]
      change ENNReal.ofReal ((1 - 1 / 2) ^ n * (1 / 2)) * ENNReal.ofReal ((2 : ℝ≥0) ^ n) = _
      rw [← ENNReal.ofReal_mul (by positivity)]; congr 1
      push_cast; rw [show (1 - 1 / 2 : ℝ) = 2⁻¹ by norm_num, inv_pow]; field_simp
    simp only [term]; exact ENNReal.tsum_const_eq_top_of_ne_zero (by positivity)
