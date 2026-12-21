/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Complexity.HardCorePredicate
import CSLibExt.Logics.Propositional.CookReckhowProperties

/-! # Hard-core predicates: a perfect predictor, a fair coin, a hidden bit and the bounds -/

open Turing Cslib.Turing Cslib.Turing.RandomTapeTM Cslib.Complexity.Classes MeasureTheory
open MetaMathlibExt.BitstringEncoding
open scoped ENNReal NNReal

namespace CSLibExtTest.HardCorePredicate

-- One transition: look at the random cell, optionally emit a bit, and halt.
private def single (emit : Option Bool → Option Bool) : RandomTapeTM 0 1 where
  start := 0
  transition _ _ w := ⟨0, fun _ ↦ (none, 0), emit (w 0), none⟩
  readOnly _ _ _ := rfl

private theorem single_time (emit) : (single emit).RunsInTime (fun _ ↦ 1) := by
  intro x r
  rw [run_eq_iterate]; rfl

private theorem single_ppt (emit) : (single emit).IsPPT :=
  ⟨1, by simpa [RunsInTime] using single_time emit⟩

private theorem single_output (emit) (x : List Bool) (r : ℤ → Bool) :
    ((single emit).run x r 1).output = (emit (some (r 0))).toList := by
  rw [run_eq_iterate]
  simp [single, Cslib.Turing.MultiTapeTM.stepWith, Cfg.workTapeSymbols, loadTape]

-- The machine that ignores its input and its tape and outputs `true`.
private theorem const_outputLaw (x : List Bool) :
    (single fun _ ↦ some true).outputLaw (single_ppt _) x [true] = 1 := by
  rw [outputLaw_apply _ _ (single_time _)]
  simp [single_output]

-- The machine that outputs its first random bit: either one-letter word has mass one half.
private theorem coin_outputLaw (x : List Bool) (b : Bool) :
    (single id).outputLaw (single_ppt id) x [b] = (2 : ℝ≥0∞)⁻¹ := by
  rw [outputLaw_apply _ _ (single_time _)]
  have he : {r : ℤ → Bool | ((single id).run x r 1).output = [b]} =
      (fun r : ℤ → Bool ↦ r 0) ⁻¹' {b} := by ext; simp [single_output]
  rw [he, ← Measure.map_apply (measurable_pi_apply 0) (measurableSet_singleton b), tapeLaw,
    Measure.infinitePi_map_eval]
  cases b <;> simp <;> norm_num [unitInterval.toNNReal, unitInterval.symm] <;>
    change ((1 / 2 : ℝ≥0) : ℝ≥0∞) = _ <;> norm_num

-- The constant machine predicts the constant predicate `true` with certainty, at every length.
example (f : List Bool → List Bool) (n : ℕ) :
    hardCorePredictSucc f (fun _ ↦ true) (single fun _ ↦ some true) (single_ppt _) n = 1 := by
  simp [hardCorePredictSucc, const_outputLaw]

-- So no constant predicate `true` is hard-core: an excess of `1/2` over `1/2` is not negligible.
example (f : List Bool → List Bool) : ¬ IsHardCorePredicate f (fun _ ↦ true) := by
  rintro ⟨-, -, h⟩
  obtain ⟨e, he, hle⟩ := h 0 1 _ (single_ppt fun _ ↦ some true)
  obtain ⟨N, hN⟩ := he 1
  have h1 := hle (max N 3)
  have h2 := hN (max N 3) (le_max_left _ _)
  simp only [hardCorePredictSucc, const_outputLaw, ENNReal.toReal_one, Finset.sum_const,
    Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul,
    mul_one] at h1
  have h3 : (3 : ℚ) ≤ (max N 3 : ℕ) := by exact_mod_cast le_max_right N 3
  have h4 : (1 : ℚ) / (max N 3 : ℕ) ^ 1 ≤ 1 / 3 := by
    rw [pow_one]; exact one_div_le_one_div_of_le (by norm_num) h3
  have h5 : ((2 : ℝ) ^ max N 3 / 2 ^ max N 3) = 1 := div_self (by positivity)
  push_cast at h1
  rw [h5] at h1
  have h6 : (1 / 2 : ℝ) ≤ ((1 / 3 : ℚ) : ℝ) := by
    calc (1 / 2 : ℝ) = 1 - 1 / 2 := by norm_num
      _ ≤ (e (max N 3) : ℝ) := h1
      _ ≤ ((1 / 3 : ℚ) : ℝ) := by exact_mod_cast h2.trans h4
  norm_num at h6

-- A fair coin predicts every predicate of every function with probability exactly one half.
example (f : List Bool → List Bool) (b : List Bool → Bool) (n : ℕ) :
    hardCorePredictSucc f b (single id) (single_ppt id) n = 1 / 2 := by
  simp only [hardCorePredictSucc, coin_outputLaw, ENNReal.toReal_inv, ENNReal.toReal_ofNat,
    Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
    nsmul_eq_mul]
  push_cast
  field_simp

-- Every success probability lies in `[0, 1]`.
example (f : List Bool → List Bool) (b : List Bool → Bool) {k s : ℕ} (M : RandomTapeTM k s)
    (hM : M.IsPPT) (n : ℕ) :
    hardCorePredictSucc f b M hM n ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨hardCorePredictSucc_nonneg f b M hM n, hardCorePredictSucc_le_one f b M hM n⟩

-- Hard-core predicates are polynomial-time computable, and so is the function.
example (f : List Bool → List Bool) (b : List Bool → Bool) (h : IsHardCorePredicate f b) :
    MetaMathlibExt.ComplexityTheory.IsPolyTime f ∧ MetaMathlibExt.ComplexityTheory.IsPolyTime b :=
  ⟨h.1, h.2.1⟩

-- A constant map hides the first bit of its input: at every positive length, every predictor
-- outputs that bit with probability at most `1/2`.
private theorem hidden_bound {k s : ℕ} (M : RandomTapeTM k s) (hM : M.IsPPT) (m : ℕ) :
    hardCorePredictSucc (fun _ ↦ []) (fun x ↦ x.headD false) M hM (m + 1) ≤ 1 / 2 := by
  unfold hardCorePredictSucc
  set μ := M.outputLaw hM (bitEncode (List.replicate (m + 1) true, ([] : List Bool)))
  have hx : ∀ x : Fin (m + 1) → Bool, (List.ofFn x).headD false = x 0 := by
    intro x; simp [List.ofFn_succ]
  simp only [hx]
  have key : ∑ x : Fin (m + 1) → Bool, (μ [x 0]).toReal =
      2 ^ m * ((μ [false]).toReal + (μ [true]).toReal) := by
    rw [← (Fin.consEquiv fun _ ↦ Bool).sum_comp, Fintype.sum_prod_type]
    simp [Fin.consEquiv, Finset.sum_const]
    ring
  have hle : μ [false] + μ [true] ≤ 1 := by
    have h := sum_le_tsum (f := fun y ↦ μ y) ({[false], [true]} : Finset (List Bool))
    rw [Finset.sum_pair (by decide), PMF.tsum_coe] at h
    exact h
  have hr : (μ [false]).toReal + (μ [true]).toReal ≤ 1 := by
    rw [← ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)]
    exact (ENNReal.toReal_mono ENNReal.one_ne_top hle).trans_eq ENNReal.toReal_one
  rw [key, div_le_iff₀ (by positivity), pow_succ]
  nlinarith [pow_pos (show (0 : ℝ) < 2 by norm_num) m]

-- So every predictor meets the negligible bound for that bit (length `0` is absorbed by `e 0`).
private theorem hidden_predictors (k s : ℕ) (M : RandomTapeTM k s) (hM : M.IsPPT) :
    ∃ e : ℕ → ℚ, Negligible e ∧ ∀ n,
      hardCorePredictSucc (fun _ ↦ []) (fun x ↦ x.headD false) M hM n - 1 / 2 ≤ e n := by
  refine ⟨fun n ↦ if n = 0 then 1 else 0, fun c ↦ ⟨1, fun n hn ↦ ?_⟩, fun n ↦ ?_⟩
  · simp only [show n ≠ 0 by omega, ite_false]; positivity
  · cases n with
    | zero =>
      have := hardCorePredictSucc_le_one (fun _ ↦ []) (fun x ↦ x.headD false) M hM 0
      show _ - 1 / 2 ≤ ((1 : ℚ) : ℝ)
      push_cast; linarith
    | succ m =>
      have := hidden_bound M hM m
      simp only [Nat.succ_ne_zero, ite_false]; push_cast; linarith

-- The definition is not vacuous: the first bit is hard-core for a constant map as soon as the
-- first bit is polynomial-time computable.
example (hb : MetaMathlibExt.ComplexityTheory.IsPolyTime fun x : List Bool ↦ x.headD false) :
    IsHardCorePredicate (fun _ ↦ []) (fun x ↦ x.headD false) :=
  ⟨Cslib.Complexity.isPolyTime_const _, hb, hidden_predictors⟩

end CSLibExtTest.HardCorePredicate
