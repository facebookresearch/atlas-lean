/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Distributions.BernoulliTrialsSuccess
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Independence.InfinitePi

/-! Tests for successes among independent Bernoulli trials. The coordinates of the product of
Bernoulli(`p`) laws on `ℕ → Bool` satisfy the hypotheses of the results (independent, each `true`
with probability `p`), and a constant number of trials is independent of them. With `p = 1/2`,
the first two trials all fail with probability `1/4` and contain a success with probability
`3/4`, also through the generating function of the constant `2`; for a number of trials that is
`0` or `2` with probability `1/2` each, `E[K] = 1` and Jensen's bound reads
`1/2 ≤ G_K(1/2) = 5/8`; and `1/2 ≤ 1 - (1/2)^2 = 3/4 ≤ 2` for `p = 1/2`, `x = 2`. -/

public section

open MeasureTheory ProbabilityTheory Real unitInterval MathlibExt.Probability

namespace MathlibExtTest.Probability.Distributions.BernoulliTrialsSuccess

/-- The product of Bernoulli(`p`) laws on the sequences of booleans. -/
noncomputable abbrev trials (p : I) : Measure (ℕ → Bool) :=
  Measure.infinitePi fun _ : ℕ ↦ bernoulliMeasure true false p

-- The coordinates are measurable, independent, and each `true` with probability `p`.
theorem trials_hyp (p : I) :
    (∀ i, Measurable fun ω : ℕ → Bool ↦ ω i) ∧
      iIndepFun (fun i (ω : ℕ → Bool) ↦ ω i) (trials p) ∧
      ∀ i, (trials p).real {ω | ω i = true} = p := by
  refine ⟨fun i ↦ measurable_pi_apply i, ?_, fun i ↦ ?_⟩
  · exact iIndepFun_infinitePi (X := fun _ (b : Bool) ↦ b) fun _ ↦ measurable_id
  · have h := (measurePreserving_eval_infinitePi
      (fun _ : ℕ ↦ bernoulliMeasure true false p) i).measureReal_preimage
      (s := {true}) (measurableSet_singleton true).nullMeasurableSet
    rw [bernoulliMeasure_real_apply_of_mem_of_notMem p (measurableSet_singleton true) rfl
      (by simp)] at h
    exact h

/-- The success probability `1/2`. -/
noncomputable abbrev half : I := ⟨1 / 2, by norm_num, by norm_num⟩

-- With `p = 1/2` the first two trials all fail with probability `1/4`.
example : (trials half).real {ω | ∀ i < 2, ω i = false} = 1 / 4 := by
  obtain ⟨hm, hind, hp⟩ := trials_hyp half
  rw [measureReal_forall_lt_eq_pow hm hind hp 2]
  norm_num

-- ... and contain a success with probability `3/4`.
example : (trials half).real {ω | ∃ i < 2, ω i = true} = 3 / 4 := by
  obtain ⟨hm, hind, hp⟩ := trials_hyp half
  rw [measureReal_exists_lt_eq_one_sub_pow hm hind hp 2]
  norm_num

-- A constant number `2` of trials is independent of the trials; through its generating
-- function `G(s) = s^2`, the probability of a success is again `1 - (1/2)^2 = 3/4`.
example : (trials half).real {ω | ∃ i < (fun _ ↦ 2) ω, ω i = true} = 3 / 4 := by
  obtain ⟨hm, hind, hp⟩ := trials_hyp half
  rw [measureReal_exists_lt_eq_one_sub_pgf measurable_const hm hind hp
    (indepFun_const_left _ _), pgf_def, integral_const, probReal_univ, one_smul]
  norm_num

-- A number of trials that is `0` or `2` with probability `1/2` each has mean `1`, and
-- `(1/2)^1 ≤ G(1/2) = (1/2) (1/2)^2 + (1/2) (1/2)^0 = 5/8`.
example : (1 / 2 : ℝ) ^ (∫ b, ((if b then 2 else 0 : ℕ) : ℝ) ∂bernoulliMeasure true false half) =
      1 / 2 ∧
    pgf (fun b : Bool ↦ if b then 2 else 0) (bernoulliMeasure true false half) (1 / 2) = 5 / 8 ∧
    (1 / 2 : ℝ) ^ (∫ b, ((if b then 2 else 0 : ℕ) : ℝ) ∂bernoulliMeasure true false half) ≤
      pgf (fun b : Bool ↦ if b then 2 else 0) (bernoulliMeasure true false half) (1 / 2) := by
  have hmean : ∫ b, ((if b then 2 else 0 : ℕ) : ℝ) ∂bernoulliMeasure true false half = 1 := by
    rw [integral_bernoulliMeasure]
    norm_num
  refine ⟨by rw [hmean, rpow_one], ?_, rpow_integral_le_pgf measurable_from_top
    (integrable_bernoulliMeasure _ _ _ _) (by norm_num) (by norm_num)⟩
  rw [pgf_def, integral_bernoulliMeasure]
  norm_num

-- The bounds at `p = 1/2`, `x = 2`: `1/2 ≤ 1 - (1/2)^2 = 3/4 ≤ 2`.
example : (1 / 2 : ℝ) * 2 / (1 + 1 / 2 * 2) ≤ 1 - (1 - 1 / 2) ^ (2 : ℝ) ∧
    1 - (1 - 1 / 2 : ℝ) ^ (2 : ℝ) ≤ 1 / 2 * 2 / (1 - 1 / 2) ∧
    1 - (1 - 1 / 2 : ℝ) ^ (2 : ℝ) = 3 / 4 := by
  refine ⟨div_one_add_le_one_sub_rpow (by norm_num) (by norm_num) (by norm_num),
    one_sub_rpow_le_mul_div (by norm_num) (by norm_num), ?_⟩
  rw [rpow_two]
  norm_num

end MathlibExtTest.Probability.Distributions.BernoulliTrialsSuccess
