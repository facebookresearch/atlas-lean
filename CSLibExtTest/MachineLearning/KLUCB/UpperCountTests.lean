/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.MachineLearning.KLUCB.UpperCount

/-!
# KL-UCB pull-count bound tests

Two arms: arm `1` always pays `1` and arm `0` always pays `0`. With the levels `η = 0` and
`θ = 1/2`, the relative entropy `d(0, 1/2)` is `log 2`, and

* on the reward stacks of these rewards, KL-UCB plays arm `0` at most
  `2 + max (f(n), 0) / log 2` times in `n` rounds (`pullCount_klRun_le`);
* for the Bernoulli bandit with success probabilities `0` and `1`, the expected number of plays
  of arm `0` in `n` rounds is at most `2 + max (f(n), 0) / log 2`
  (`integral_pullCount_klucb_le`), where `f(n) = log n + 3 log log n`.
-/

namespace CSLibExtTest.MachineLearning.KLUCB

open MeasureTheory ProbabilityTheory Finset
open Cslib.MachineLearning Cslib.MachineLearning.Bandit Cslib.MachineLearning.KLUCB
open MathlibExt.InformationTheory
open scoped ENNReal unitInterval

/-! ## The levels -/

/-- The level `1/2` in `[0, 1]`. -/
noncomputable def half : I := ⟨1 / 2, by norm_num, by norm_num⟩

theorem zero_lt_half : (0 : I) < half := by
  change ((0 : I) : ℝ) < (half : ℝ)
  norm_num [half]

theorem half_lt_one : half < 1 := by
  change (half : ℝ) < ((1 : I) : ℝ)
  norm_num [half]

/-- The relative entropy of the Bernoulli law of parameter `0` with respect to that of parameter
`1/2` is `log 2`. -/
theorem toReal_binaryRelativeEntropy_zero_half :
    (binaryRelativeEntropy 0 half).toReal = Real.log 2 := by
  have h0 : half ≠ 0 := ne_of_gt zero_lt_half
  have h1 : half ≠ 1 := ne_of_lt half_lt_one
  rw [binaryRelativeEntropy_eq_ofReal 0 half (fun h ↦ absurd h h0) (fun h ↦ absurd h h1)]
  have hv : (half : ℝ) = 1 / 2 := rfl
  have hz : ((0 : I) : ℝ) = 0 := rfl
  rw [hv, hz, ENNReal.toReal_ofReal (by norm_num [Real.log_nonneg])]
  norm_num

/-! ## The pathwise bound -/

/-- The stacks on which arm `1` always pays `1` and arm `0` always pays `0`. -/
noncomputable def xs : ℕ → Fin 2 → ℝ := fun _ j ↦ if j = 1 then 1 else 0

theorem stackRate_xs_zero (s : ℕ) : stackRate 0 s xs = 0 := by
  have h : stackHits 0 s xs = 0 := by simp [stackHits, xs]
  apply Subtype.ext
  simp [stackRate, h, ofCounts]

theorem stackRate_xs_one {s : ℕ} (hs : 1 ≤ s) : stackRate 1 s xs = 1 := by
  have h : stackHits 1 s xs = s := by simp [stackHits, xs]
  have hs' : (s : ℝ) ≠ 0 := by positivity
  apply Subtype.ext
  simp [stackRate, h, ofCounts, div_self hs']

/-- On these stacks, KL-UCB plays arm `0` at most `2 + max (f(n), 0) / log 2` times in `n`
rounds. -/
example (n : ℕ) : (pullCount 0 (klRun xs n) : ℝ) ≤ 2 + max (budget n) 0 / Real.log 2 := by
  have h := pullCount_klRun_le xs 1 0 zero_lt_half half_lt_one n
  have h1 : #{s ∈ Ico 1 n | (0 : I) < stackRate 0 s xs} = 0 := by
    rw [card_eq_zero, filter_eq_empty_iff]
    intro s _ hlt
    rw [stackRate_xs_zero] at hlt
    exact lt_irrefl _ hlt
  have h2 : (∑ s ∈ Ico 1 n, if stackRate 1 s xs < half then
      Real.exp (s * (binaryRelativeEntropy (stackRate 1 s xs) half).toReal) else 0) = 0 := by
    refine sum_eq_zero fun s hs ↦ ?_
    simp [stackRate_xs_one (mem_Ico.1 hs).1, not_lt.2 half_lt_one.le]
  rw [h1, h2, toReal_binaryRelativeEntropy_zero_half] at h
  simpa using h

/-! ## The expected number of plays -/

/-- The success probabilities `0` and `1`. -/
noncomputable def p01 : Fin 2 → I := ![0, 1]

/-- Under the law of the stacks of this Bernoulli bandit, almost surely every entry of the stack
of arm `0` is `0` and every entry of the stack of arm `1` is `1`. -/
theorem ae_stack_p01 :
    ∀ᵐ x ∂UCB.stackLaw (bernoulliBandit p01), ∀ m : ℕ, x m 0 = 0 ∧ x m 1 = 1 := by
  rw [ae_all_iff]
  intro m
  have hj : ∀ (j : Fin 2) (c : ℝ), (bernoulliBandit p01).law j = Measure.dirac c →
      ∀ᵐ x ∂UCB.stackLaw (bernoulliBandit p01), x m j = c := by
    intro j c hlaw
    have hm : Measurable fun x : ℕ → Fin 2 → ℝ ↦ x m j :=
      (measurable_pi_apply j).comp (measurable_pi_apply m)
    have hb : ∀ᵐ y ∂(bernoulliBandit p01).law j, y = c := by
      rw [hlaw, ae_dirac_eq]
      exact Filter.eventually_pure.2 rfl
    rw [← map_stack_apply (bernoulliBandit p01) m j] at hb
    exact ae_of_ae_map hm.aemeasurable hb
  have h0 := hj 0 0 (by simp [p01, bernoulliMeasure_zero])
  have h1 := hj 1 1 (by simp [p01, bernoulliMeasure_one])
  filter_upwards [h0, h1] with x hx0 hx1
  exact ⟨hx0, hx1⟩

/-- For the Bernoulli bandit with success probabilities `0` and `1`, the expected number of plays
of arm `0` in `n` rounds of KL-UCB is at most `2 + max (f(n), 0) / log 2`. -/
example (n : ℕ) :
    ∫ h, (pullCount 0 h : ℝ) ∂canonicalLaw (bernoulliBandit p01) klucb n ≤
      2 + max (budget n) 0 / Real.log 2 := by
  have h := integral_pullCount_klucb_le (bernoulliBandit p01) 1 0 zero_lt_half half_lt_one n
  have hA : ∀ s,
      (UCB.stackLaw (bernoulliBandit p01)).real {x | (0 : I) < stackRate 0 s x} = 0 := by
    intro s
    rw [measureReal_def, (measure_eq_zero_iff_ae_notMem).2, ENNReal.toReal_zero]
    filter_upwards [ae_stack_p01] with x hx
    have h0 : ∀ m, x m 0 = 0 := fun m ↦ (hx m).1
    have hh : stackHits 0 s x = 0 := by simp [stackHits, h0]
    have hr : stackRate 0 s x = 0 := by
      apply Subtype.ext
      simp [stackRate, hh, ofCounts]
    simp [hr]
  have hB : ∀ s ∈ Icc 1 n, (∫ x, (if stackRate 1 s x ≤ half then
      Real.exp (s * (binaryRelativeEntropy (stackRate 1 s x) half).toReal) else 0)
        ∂UCB.stackLaw (bernoulliBandit p01)) = 0 := by
    intro s hs
    refine integral_eq_zero_of_ae ?_
    filter_upwards [ae_stack_p01] with x hx
    have h1 : ∀ m, x m 1 = 1 := fun m ↦ (hx m).2
    have hh : stackHits 1 s x = s := by simp [stackHits, h1]
    have hs' : (s : ℝ) ≠ 0 := by have := (mem_Icc.1 hs).1; positivity
    have hr : stackRate 1 s x = 1 := by
      apply Subtype.ext
      simp [stackRate, hh, ofCounts, div_self hs']
    simp [hr, not_le.2 half_lt_one]
  rw [sum_eq_zero fun s _ ↦ hA s, sum_eq_zero hB, toReal_binaryRelativeEntropy_zero_half] at h
  simpa using h

end CSLibExtTest.MachineLearning.KLUCB
