/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.BPPAmplification
public import Mathlib.Probability.Moments.SubGaussian
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Repetition with an arbitrary positive advantage

Valiant and Wootters, *CS265/CME309: Randomized Algorithms and Probabilistic Analysis*,
Lecture 1, §2, Lemma 2.2. We use independent correctness bits, not necessarily identically
distributed. A tie is counted as failure; this also bounds the risk of any tie-breaking rule.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset Set
open scoped BigOperators

namespace Cslib.Algorithms.Lean.RandomizedConversion

/-- One-sided amplification: for reals $r, p$ with $0 \le r \le 1 - p$ and every $n$,
$r^n \le (1 - p)^n \le e^{-pn}$. With $r$ the miss probability of one independent trial, $r^n$ is
the probability that $n$ trials all miss. -/
theorem allMiss_le_exp {r p : ℝ} (hr : 0 ≤ r) (hp : r ≤ 1 - p) (n : ℕ) :
    r ^ n ≤ (1 - p) ^ n ∧ (1 - p) ^ n ≤ Real.exp (-p * n) := by
  refine ⟨pow_le_pow_left₀ hr hp _, ?_⟩
  have h : 1 - p ≤ Real.exp (-p) := by linarith [Real.add_one_le_exp (-p)]
  exact (pow_le_pow_left₀ (hr.trans hp) h n).trans_eq (by rw [← Real.exp_nat_mul]; congr 1; ring)

/-- With independent trials each correct with probability at least `1/2 + ε`, even counting
all ties as failures, the probability of a failed majority is at most `exp(-2 ε² n)`.
The majority function is the existing strict-majority operation on Boolean votes. -/
theorem majority_failure_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {n : ℕ} (v : Fin n → Ω → Bool) (hv : ∀ i, Measurable (v i))
    (hi : iIndepFun v μ) {ε : ℝ} (he : 0 < ε)
    (hgood : ∀ i, μ.real {ω | v i ω = false} ≤ 1 / 2 - ε) :
    μ.real {ω | Cslib.Complexity.BPPAmplification.majority (fun i ↦ v i ω) = false} ≤
      Real.exp (-2 * ε ^ 2 * n) := by
  classical
  by_cases hn : n = 0
  · subst n
    simp [Cslib.Complexity.BPPAmplification.majority]
  let loss (b : Bool) : ℝ := if b then 0 else 1
  let X (i : Fin n) := loss ∘ v i
  have hX (i) : Measurable (X i) := (measurable_of_countable loss).comp (hv i)
  have hμ (i) : ∫ ω, X i ω ∂μ = μ.real {ω | v i ω = false} := by
    have hx : X i = {ω | v i ω = false}.indicator (fun _ ↦ (1 : ℝ)) := by
      ext ω
      simp only [X, Function.comp_apply, loss, Set.indicator_apply, Set.mem_ofPred_eq]
      by_cases hb : v i ω = true
      · simp [hb]
      · simp [Bool.eq_false_iff.mpr hb]
    rw [hx]
    exact integral_indicator_one (μ := μ) (show MeasurableSet {ω | v i ω = false}
      from (hv i) (measurableSet_singleton false))
  have ind : iIndepFun (fun i ω ↦ X i ω - ∫ a, X i a ∂μ) μ :=
    hi.comp (fun i b ↦ loss b - ∫ a, X i a ∂μ) (fun i ↦ measurable_of_countable _)
  have sg (i) : HasSubgaussianMGF (fun ω ↦ X i ω - ∫ a, X i a ∂μ) (1 / 4) μ := by
    have h := hasSubgaussianMGF_of_mem_Icc (μ := μ) (a := 0) (b := 1) (hX i).aemeasurable
      (Filter.Eventually.of_forall fun ω ↦ (show X i ω ∈ Set.Icc 0 1 by
        dsimp [X, loss]; cases v i ω <;> norm_num))
    convert h using 1
    norm_num
  have ht : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have bound := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun ind
    (s := Finset.univ) (fun i _ ↦ sg i) (mul_nonneg ht.le he.le)
  refine le_trans (measureReal_mono (μ := μ) (s₂ := {ω | (n : ℝ) * ε ≤
    ∑ i, (X i ω - ∫ a, X i a ∂μ)}) ?_) (bound.trans_eq ?_)
  · intro ω hω
    have hcount : (Finset.univ.filter (fun i ↦ v i ω = true)).card ≤ n / 2 :=
      Nat.le_of_not_gt (of_decide_eq_false hω)
    have count' : ((Finset.univ.filter (fun i ↦ v i ω = true)).card : ℝ) ≤ n / 2 := by
      have hc := Nat.le_trans (Nat.mul_le_mul_right 2 hcount) (Nat.div_mul_le_self n 2)
      have hc' : ((Finset.univ.filter (fun i ↦ v i ω = true)).card : ℝ) * 2 ≤ n := by
        exact_mod_cast hc
      linarith
    have loss_sum : ∑ i, X i ω = n - ((Finset.univ.filter (fun i ↦ v i ω = true)).card : ℝ) := by
      have hl (i) : X i ω = 1 - (if v i ω = true then (1 : ℝ) else 0) := by
        dsimp [X, loss]; cases v i ω <;> norm_num
      simp_rw [hl]
      rw [Finset.sum_sub_distrib]
      simp [Finset.sum_boole]
    have hmean : ∑ i, (∫ a, X i a ∂μ) ≤ n * (1 / 2 - ε) := by
      simpa [mul_sub] using
        Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ (hμ i).le.trans (hgood i)
    change (n : ℝ) * ε ≤ ∑ i, (X i ω - ∫ a, X i a ∂μ)
    rw [Finset.sum_sub_distrib, loss_sum]
    linarith
  · congr 1
    simp
    field_simp
    ring

end Cslib.Algorithms.Lean.RandomizedConversion
