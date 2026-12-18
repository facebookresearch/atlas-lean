/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Neuroscience.WordSurprisalWordSurprisalSpec
import Mathlib.Tactic.NormNum

/-!
# Word surprisal tests

Tests for `wordSurprisal_spec` on a two-sentence distribution over `Bool`: `[false]` and
`[false, true]`, each with mass `1 / 2`. After the prefix `[false]`, termination and the word
`true` each have conditional probability `1 / 2` (one bit of surprisal at base two), while the
word `false` has conditional probability `0` (infinite surprisal). The prefix `[false, true]`
has probability `1 / 2`; termination after it has conditional probability `1` and zero surprisal.
-/

namespace DomainsTest.Biology.Neuroscience.WordSurprisalWordSurprisalSpec

open WantedExt.Biology.WordSurprisalWanted
open scoped ENNReal NNReal

-- Two sentences over `Bool`: `[false]` and `[false, true]`, each with mass `1 / 2`.
noncomputable def testF : List Bool → ℝ≥0∞ :=
  fun x => if x = [false] then (1 / 2 : ℝ≥0∞) else if x = [false, true] then 1 / 2 else 0

theorem testF_self_left : testF [false] = 1 / 2 := by simp [testF]

theorem testF_self_right : testF [false, true] = 1 / 2 := by simp [testF]

private theorem testF_outside {x : List Bool}
    (hx : x ∉ ({[false], [false, true]} : Finset (List Bool))) : testF x = 0 := by
  have hx' : x ≠ [false] ∧ x ≠ [false, true] := by
    simpa [Finset.mem_insert, Finset.mem_singleton] using hx
  simp [testF, hx'.1, hx'.2]

theorem test_mem_tail : ([false] : List Bool) ∉ ({[false, true]} : Finset (List Bool)) := by
  decide

-- The two-sentence distribution as a `PMF`.
noncomputable def testP : PMF (List Bool) :=
  PMF.ofFinset testF {[false], [false, true]} (by
    rw [Finset.sum_insert test_mem_tail, Finset.sum_singleton]
    rw [testF_self_left, testF_self_right]
    exact ENNReal.add_halves 1) (fun a ha => testF_outside ha)

theorem testP_apply_left : testP [false] = 1 / 2 := by simp [testP, testF]

theorem testP_apply_right : testP [false, true] = 1 / 2 := by simp [testP, testF]

private theorem test_tsum (t : Set (List Bool)) :
    (∑' x, t.indicator testF x)
      = ∑ x ∈ ({[false], [false, true]} : Finset (List Bool)), t.indicator testF x := by
  refine tsum_eq_sum (s := {[false], [false, true]}) ?_
  intro x hx
  have hfx : testF x = 0 := testF_outside hx
  simp [Set.indicator, hfx]

-- Both sentences begin with `[false]`.
theorem test_prefix_cons : prefixProbability testP [false] = 1 := by
  have hm0 : ([false] : List Bool) ∈ {y | [false] <+: y} := by decide
  have hm1 : ([false, true] : List Bool) ∈ {y | [false] <+: y} := by decide
  simp only [prefixProbability, testP, PMF.toOuterMeasure_ofFinset_apply]
  rw [test_tsum]
  rw [Finset.sum_insert test_mem_tail, Finset.sum_singleton]
  rw [Set.indicator_of_mem hm0 _, Set.indicator_of_mem hm1 _]
  rw [testF_self_left, testF_self_right]
  exact ENNReal.add_halves 1

-- Only the two-word sentence begins with `[false, true]`.
theorem test_prefix_cons_true : prefixProbability testP [false, true] = 1 / 2 := by
  have hn0 : ([false] : List Bool) ∉ {y | [false, true] <+: y} := by decide
  have hm1 : ([false, true] : List Bool) ∈ {y | [false, true] <+: y} := by decide
  simp only [prefixProbability, testP, PMF.toOuterMeasure_ofFinset_apply]
  rw [test_tsum]
  rw [Finset.sum_insert test_mem_tail, Finset.sum_singleton]
  rw [Set.indicator_of_notMem hn0 _, Set.indicator_of_mem hm1 _, testF_self_right, zero_add]

-- No sentence begins with `[false, false]`.
theorem test_prefix_cons_false : prefixProbability testP [false, false] = 0 := by
  have hn0 : ([false] : List Bool) ∉ {y | [false, false] <+: y} := by decide
  have hn1 : ([false, true] : List Bool) ∉ {y | [false, false] <+: y} := by decide
  simp only [prefixProbability, testP, PMF.toOuterMeasure_ofFinset_apply]
  rw [test_tsum]
  rw [Finset.sum_insert test_mem_tail, Finset.sum_singleton]
  rw [Set.indicator_of_notMem hn0 _, Set.indicator_of_notMem hn1 _, add_zero]

-- After `[false]`, termination has conditional probability `1 / 2`.
theorem test_next_none : nextSymbolProbability testP [false] none = 1 / 2 := by
  simp only [nextSymbolProbability, nextSymbolMass]
  rw [testP_apply_left, test_prefix_cons, div_one]

-- After `[false]`, the word `true` has conditional probability `1 / 2`.
theorem test_next_some_true : nextSymbolProbability testP [false] (some true) = 1 / 2 := by
  simp only [nextSymbolProbability, nextSymbolMass]
  rw [show [false] ++ [true] = [false, true] from rfl, test_prefix_cons_true,
    test_prefix_cons, div_one]

-- After `[false]`, the word `false` has conditional probability `0`.
theorem test_next_some_false : nextSymbolProbability testP [false] (some false) = 0 := by
  simp only [nextSymbolProbability, nextSymbolMass]
  rw [show [false] ++ [false] = [false, false] from rfl, test_prefix_cons_false,
    test_prefix_cons, ENNReal.zero_div]

theorem test_hu : 0 < prefixProbability testP [false] := by
  rw [test_prefix_cons]
  exact zero_lt_one

theorem test_next_none_ne : nextSymbolProbability testP [false] none ≠ 0 := by
  rw [test_next_none]
  norm_num

private theorem test_hu_true : 0 < prefixProbability testP [false, true] := by
  rw [test_prefix_cons_true]
  norm_num

private theorem test_next_none_true : nextSymbolProbability testP [false, true] none = 1 := by
  simp only [nextSymbolProbability, nextSymbolMass]
  rw [testP_apply_right, test_prefix_cons_true]
  exact ENNReal.div_self (by norm_num) (by norm_num)

example : wordSurprisal testP 2 [false, true] none = 0 := by
  have h := (wordSurprisal_spec testP 2 one_lt_two [false, true] test_hu_true none).2.2.2.1
  simpa [test_next_none_true] using h

example : wordSurprisal testP 2 [false] (some true) = 1 := by
  have h := (wordSurprisal_spec testP 2 one_lt_two [false] test_hu (some true)).2.2.2.1
  rw [test_next_some_true] at h
  have hne : (1 / 2 : ℝ≥0∞) ≠ 0 := by norm_num
  rw [ite_eq_right hne] at h
  have ht : (1 / 2 : ℝ≥0∞).toReal = 1 / 2 := by norm_num
  have hlog : Real.logb 2 (1 / 2 : ℝ≥0∞).toReal = -1 := by
    rw [ht]
    have h2 : (1 / 2 : ℝ) = 2⁻¹ := by norm_num
    rw [h2, Real.logb_inv, Real.logb_self_eq_one one_lt_two]
  simpa [hlog] using h

-- The empty prefix has probability one.
example : prefixProbability testP [] = 1 :=
  (wordSurprisal_spec testP 2 one_lt_two [false] test_hu none).1

-- A conditional probability is at most one.
example : (1 / 2 : ℝ≥0∞) ≤ 1 := by
  have h := (wordSurprisal_spec testP 2 one_lt_two [false] test_hu none).2.1
  rwa [test_next_none] at h

-- The base-2 logarithm of a positive conditional probability is nonpositive.
example : 0 ≤ -Real.logb 2 (1 / 2 : ℝ≥0∞).toReal := by
  have h := (wordSurprisal_spec testP 2 one_lt_two [false] test_hu none).2.2.1 test_next_none_ne
  rwa [test_next_none] at h

-- At base two, word surprisal is the bit surprisal.
example : wordSurprisal testP 2 [false] none = InformationTheory.surprisal (1 / 2 : ℝ≥0∞) := by
  have h := (wordSurprisal_spec testP 2 one_lt_two [false] test_hu none).2.2.2.2
  rwa [test_next_none] at h

-- Observing the end of the one-word sentence costs one bit.
example : wordSurprisal testP 2 [false] none = 1 := by
  have h := (wordSurprisal_spec testP 2 one_lt_two [false] test_hu none).2.2.2.1
  rw [ite_eq_right test_next_none_ne] at h
  rw [test_next_none] at h
  have ht : (1 / 2 : ℝ≥0∞).toReal = 1 / 2 := by norm_num
  have hlog : Real.logb 2 (1 / 2 : ℝ≥0∞).toReal = -1 := by
    rw [ht]
    have h2 : (1 / 2 : ℝ) = 2⁻¹ := by norm_num
    rw [h2, Real.logb_inv, Real.logb_self_eq_one one_lt_two]
  rw [hlog, neg_neg, ENNReal.ofReal_one] at h
  exact h

-- At base four, observing the end of the one-word sentence costs half a digit.
example : wordSurprisal testP 4 [false] none = 1 / 2 := by
  have hb4 : (1 : ℝ) < 4 := by norm_num
  have h := (wordSurprisal_spec testP 4 hb4 [false] test_hu none).2.2.2.1
  rw [ite_eq_right test_next_none_ne] at h
  rw [test_next_none] at h
  have ht : (1 / 2 : ℝ≥0∞).toReal = 1 / 2 := by norm_num
  have hlog : Real.logb 4 (1 / 2 : ℝ≥0∞).toReal = -(1 / 2) := by
    rw [ht]
    have h2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
    have h4 : (4 : ℝ) = 2 ^ 2 := by norm_num
    have h12 : (1 / 2 : ℝ) = 2⁻¹ := by norm_num
    rw [Real.logb, h4, h12, Real.log_pow, Real.log_inv]
    field_simp
    norm_num
  rw [hlog, neg_neg] at h
  have hof : ENNReal.ofReal (1 / 2 : ℝ) = (1 / 2 : ℝ≥0∞) := by
    have h2nn : (1 / 2 : ℝ) = ((2⁻¹ : ℝ≥0) : ℝ) := by norm_num
    rw [h2nn, ENNReal.ofReal_coe_nnreal, ENNReal.coe_inv_two]
    norm_num only [one_div]
  rw [hof] at h
  exact h

-- An impossible continuation has infinite surprisal at base four as well.
example : wordSurprisal testP 4 [false] (some false) = ∞ := by
  have hb4 : (1 : ℝ) < 4 := by norm_num
  have h := (wordSurprisal_spec testP 4 hb4 [false] test_hu (some false)).2.2.2.1
  rw [ite_eq_left test_next_some_false] at h
  exact h

-- An impossible continuation has infinite surprisal.
example : wordSurprisal testP 2 [false] (some false) = ∞ := by
  have h := (wordSurprisal_spec testP 2 one_lt_two [false] test_hu (some false)).2.2.2.1
  rw [ite_eq_left test_next_some_false] at h
  exact h

end DomainsTest.Biology.Neuroscience.WordSurprisalWordSurprisalSpec
