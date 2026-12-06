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
`1/2 ≤ G_K(1/2) = 5/8`, and, with that number independent of the trials, a success occurs among
the first `K` trials with probability `1 - 5/8 = 3/8 ≤ 1 - (1/2)^{E[K]} = 1/2`; and
`1/2 ≤ 1 - (1/2)^2 = 3/4 ≤ 2` for `p = 1/2`, `x = 2`. -/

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

/-! ### A random number of trials, independent of them -/

/-- The product of `Ber(true, false, 1/2)` with the trials: the first coordinate decides the
number of trials, `2` or `0` with probability `1/2` each, independently of the trials. -/
noncomputable abbrev joint : Measure (Bool × (ℕ → Bool)) :=
  (bernoulliMeasure true false half).prod (trials half)

/-- The number of trials: `2` if the first coordinate is `true`, `0` otherwise. -/
def count (b : Bool) : ℕ := if b then 2 else 0

-- The hypotheses of `measureReal_exists_lt_eq_one_sub_pgf` hold for this random number of trials.
theorem joint_hyp :
    Measurable (fun ω : Bool × (ℕ → Bool) ↦ count ω.1) ∧
      (∀ i, Measurable fun ω : Bool × (ℕ → Bool) ↦ ω.2 i) ∧
      iIndepFun (fun i (ω : Bool × (ℕ → Bool)) ↦ ω.2 i) joint ∧
      (∀ i, joint.real {ω | ω.2 i = true} = 1 / 2) ∧
      IndepFun (fun ω : Bool × (ℕ → Bool) ↦ count ω.1) (fun ω i ↦ ω.2 i) joint := by
  have hsnd : joint.map Prod.snd = trials half := by
    rw [Measure.map_snd_prod, measure_univ, one_smul]
  have hmarg : ∀ i, joint.map (fun ω : Bool × (ℕ → Bool) ↦ ω.2 i) =
      bernoulliMeasure true false half := fun i ↦ by
    rw [show (fun ω : Bool × (ℕ → Bool) ↦ ω.2 i) = (fun x : ℕ → Bool ↦ x i) ∘ Prod.snd from rfl,
      ← Measure.map_map (measurable_pi_apply i) measurable_snd, hsnd,
      Measure.infinitePi_map_eval]
  have hm : ∀ i, Measurable fun ω : Bool × (ℕ → Bool) ↦ ω.2 i := fun i ↦
    (measurable_pi_apply i).comp measurable_snd
  refine ⟨(measurable_from_top (f := count)).comp measurable_fst, hm, ?_, fun i ↦ ?_, ?_⟩
  · rw [iIndepFun_iff_map_fun_eq_infinitePi_map hm]
    simp_rw [hmarg]
    exact hsnd
  · have h := map_measureReal_apply (hm i) (measurableSet_singleton true) (μ := joint)
    rw [hmarg i, bernoulliMeasure_real_apply_of_mem_of_notMem half (measurableSet_singleton true)
      rfl (by simp)] at h
    exact h.symm
  · exact indepFun_prod (X := count) (Y := id) measurable_from_top measurable_id

-- The number of trials has mean `1` and generating function `G(1/2) = (1/2)(1/2)^2 + 1/2 = 5/8`;
-- so the first `K` trials contain a success with probability `1 - 5/8 = 3/8`, at most
-- `1 - (1/2)^{E[K]} = 1/2`.
example : joint.real {ω | ∃ i < count ω.1, ω.2 i = true} = 3 / 8 ∧
    joint.real {ω | ∃ i < count ω.1, ω.2 i = true} ≤
      1 - (1 - 1 / 2) ^ (∫ ω, (count ω.1 : ℝ) ∂joint) ∧
    1 - (1 - 1 / 2 : ℝ) ^ (∫ ω, (count ω.1 : ℝ) ∂joint) = 1 / 2 := by
  obtain ⟨hK, hm, hind, hp, hKξ⟩ := joint_hyp
  have hmean : ∫ ω, (count ω.1 : ℝ) ∂joint = 1 := by
    rw [integral_fun_fst (f := fun b ↦ (count b : ℝ)), probReal_univ, one_smul,
      integral_bernoulliMeasure]
    norm_num [count]
  have hint : Integrable (fun ω : Bool × (ℕ → Bool) ↦ (count ω.1 : ℝ)) joint :=
    Integrable.of_bound ((measurable_from_top (f := fun b ↦ (count b : ℝ))).comp
      measurable_fst).aestronglyMeasurable 2
      (ae_of_all _ fun ω ↦ by cases ω.1 <;> norm_num [count])
  have hpgf : pgf (fun ω : Bool × (ℕ → Bool) ↦ count ω.1) joint (1 - 1 / 2) = 5 / 8 := by
    rw [pgf_def, integral_fun_fst (f := fun b ↦ (1 - 1 / 2 : ℝ) ^ count b), probReal_univ,
      one_smul, integral_bernoulliMeasure]
    norm_num [count]
  have heq := measureReal_exists_lt_eq_one_sub_pgf hK hm hind hp hKξ
  rw [hpgf] at heq
  have hle := measureReal_exists_lt_le_one_sub_rpow hK hm hind hp hKξ hint (by norm_num)
  rw [hmean, rpow_one] at hle ⊢
  refine ⟨by rw [heq]; norm_num, hle, by norm_num⟩

-- The bounds at `p = 1/2`, `x = 2`: `1/2 ≤ 1 - (1/2)^2 = 3/4 ≤ 2`.
example : (1 / 2 : ℝ) * 2 / (1 + 1 / 2 * 2) ≤ 1 - (1 - 1 / 2) ^ (2 : ℝ) ∧
    1 - (1 - 1 / 2 : ℝ) ^ (2 : ℝ) ≤ 1 / 2 * 2 / (1 - 1 / 2) ∧
    1 - (1 - 1 / 2 : ℝ) ^ (2 : ℝ) = 3 / 4 := by
  refine ⟨div_one_add_le_one_sub_rpow (by norm_num) (by norm_num) (by norm_num),
    one_sub_rpow_le_mul_div (by norm_num) (by norm_num), ?_⟩
  rw [rpow_two]
  norm_num

end MathlibExtTest.Probability.Distributions.BernoulliTrialsSuccess
