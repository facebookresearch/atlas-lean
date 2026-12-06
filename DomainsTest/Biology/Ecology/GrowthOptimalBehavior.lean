/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Ecology.GrowthOptimalBehavior
import Mathlib.Tactic.NormNum

/-!
# Tests for the binary choice model of Bayesian behavior

The lineage size over zero, one and two generations, the growth rate and the log-fitness integral
under a point mass, and the three cases of `growthOptimalChoices`: offspring numbers that always
favor action `a` give `{1}`, ones that always favor action `b` give `{0}`, equal offspring
numbers give every choice in `[0, 1]`, and a two-point law where each action is the better one at
one point gives the single root `1 / 2`. On a point mass with offspring numbers `(2, 1)`:
`constant_maximizers_eq_growthOptimalChoices` gives the growth-optimal constant behavior `1`,
`isGrowthOptimal_iff_ae_isMaxOn` turns its optimality into conditional maximization,
`exists_growth_optimal_behavior` applies, and `time_averaged_maximizers` gives `{1}` for one
generation.

Source: A. W. Lo and R. Zhang, "The evolutionary origin of Bayesian heuristics and finite memory",
iScience 24(8) (2021), 102853, equations (1)–(3).
-/

namespace DomainsTest.Biology.Ecology.GrowthOptimalBehavior

open Domains.Biology.Ecology.GrowthOptimalBehavior MeasureTheory Set Filter
open scoped ENNReal

/-- With no generation, the lineage keeps its initial size. -/
example (n₀ : ℝ) (c xa xb : ℕ → ℝ) : lineageSize n₀ c xa xb 0 = n₀ := by
  simp [lineageSize]

/-- After one generation, the lineage is multiplied by the fitness `c 0 * xa 0 + (1 - c 0) * xb 0`
of that generation. -/
example (n₀ : ℝ) (c xa xb : ℕ → ℝ) :
    lineageSize n₀ c xa xb 1 = n₀ * (c 0 * xa 0 + (1 - c 0) * xb 0) := by
  simp [lineageSize]

/-- After two generations with offspring numbers `(2, 1)` and then `(1, 2)`, the lineage of the
choice `1 / 2` is multiplied by `3 / 2` twice. -/
example : lineageSize 1 (fun _ => 1 / 2) (fun t => if t = 0 then 2 else 1)
    (fun t => if t = 0 then 1 else 2) 2 = 9 / 4 := by
  simp [lineageSize, Finset.prod_range_succ]
  norm_num

/-- Under the point mass at `(2, 1)`, the log-fitness integral of the choice `1 / 2` is
`log (3 / 2)`. -/
example : logFitnessIntegral (Measure.dirac ((2 : ℝ), (1 : ℝ))) (1 / 2) = Real.log (3 / 2) := by
  rw [logFitnessIntegral, integral_dirac]
  norm_num

/-- With offspring numbers always `(2, 1)`, the constant behavior `1 / 2` has growth rate
`log (3 / 2)`, whatever the information. -/
example : growthRate (Measure.dirac ((2 : ℝ), (1 : ℝ))) (fun _ => ()) Prod.fst Prod.snd
    (fun _ => 1 / 2) = Real.log (3 / 2) := by
  rw [growthRate, integral_dirac]
  norm_num

/-- Offspring numbers that always favor action `a` fall in the case `{1}`. -/
example : growthOptimalChoices (Measure.dirac ((2 : ℝ), (1 : ℝ))) = {1} := by
  have h : ∫⁻ y, ENNReal.ofReal (y.2 / y.1) ∂(Measure.dirac ((2 : ℝ), (1 : ℝ))) < 1 := by
    rw [lintegral_dirac, ENNReal.ofReal_lt_one]
    norm_num
  rw [growthOptimalChoices, ite_eq_left h]

/-- Offspring numbers that always favor action `b` fall in the case `{0}`. -/
example : growthOptimalChoices (Measure.dirac ((1 : ℝ), (2 : ℝ))) = {0} := by
  have h1 : ¬ ∫⁻ y, ENNReal.ofReal (y.2 / y.1) ∂(Measure.dirac ((1 : ℝ), (2 : ℝ))) < 1 := by
    rw [lintegral_dirac, ENNReal.ofReal_lt_one]
    norm_num
  have h2 : ∫⁻ y, ENNReal.ofReal (y.1 / y.2) ∂(Measure.dirac ((1 : ℝ), (2 : ℝ))) < 1 := by
    rw [lintegral_dirac, ENNReal.ofReal_lt_one]
    norm_num
  rw [growthOptimalChoices, ite_eq_right h1, ite_eq_left h2]

/-- Equal offspring numbers for both actions fall in the case of the roots, and every choice in
`[0, 1]` is a root: the integrand vanishes. -/
example : growthOptimalChoices (Measure.dirac ((1 : ℝ), (1 : ℝ))) = Icc 0 1 := by
  have h1 : ¬ ∫⁻ y, ENNReal.ofReal (y.2 / y.1) ∂(Measure.dirac ((1 : ℝ), (1 : ℝ))) < 1 := by
    rw [lintegral_dirac, ENNReal.ofReal_lt_one]
    norm_num
  have h2 : ¬ ∫⁻ y, ENNReal.ofReal (y.1 / y.2) ∂(Measure.dirac ((1 : ℝ), (1 : ℝ))) < 1 := by
    rw [lintegral_dirac, ENNReal.ofReal_lt_one]
    norm_num
  rw [growthOptimalChoices, ite_eq_right h1, ite_eq_right h2]
  ext c
  simp only [mem_ofPred_eq, and_iff_left_iff_imp]
  intro _
  refine ⟨(integrable_const (0 : ℝ)).congr ?_, ?_⟩
  · filter_upwards [ae_eq_dirac (fun y : ℝ × ℝ => (y.1 - y.2) / (c * y.1 + (1 - c) * y.2))]
      with y hy
    rw [hy]
    simp
  · rw [integral_dirac]
    simp

/-- The two-point law giving the offspring numbers `(2, 1)` and `(1, 2)` probability `1 / 2` each:
each action is the better one at one of the two points. -/
private noncomputable def twoPoint : Measure (ℝ × ℝ) :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac ((2 : ℝ), (1 : ℝ)) +
    (1 / 2 : ℝ≥0∞) • Measure.dirac ((1 : ℝ), (2 : ℝ))

private lemma lintegral_twoPoint (g : ℝ × ℝ → ℝ≥0∞) :
    ∫⁻ y, g y ∂twoPoint = 1 / 2 * g (2, 1) + 1 / 2 * g (1, 2) := by
  rw [twoPoint, lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
    lintegral_dirac, lintegral_dirac, smul_eq_mul, smul_eq_mul]

private lemma integrable_twoPoint (f : ℝ × ℝ → ℝ) : Integrable f twoPoint :=
  ((integrable_dirac (by simp)).smul_measure (by simp)).add_measure
    ((integrable_dirac (by simp)).smul_measure (by simp))

private lemma integral_twoPoint (f : ℝ × ℝ → ℝ) :
    ∫ y, f y ∂twoPoint = f (2, 1) / 2 + f (1, 2) / 2 := by
  rw [twoPoint, integral_add_measure ((integrable_dirac (by simp)).smul_measure (by simp))
    ((integrable_dirac (by simp)).smul_measure (by simp)), integral_smul_measure,
    integral_smul_measure, integral_dirac, integral_dirac]
  simp only [ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat, smul_eq_mul]
  ring

private lemma one_le_twoPoint_sum (a : ℝ) :
    (1 : ℝ≥0∞) ≤ 1 / 2 * ENNReal.ofReal a + 1 / 2 * ENNReal.ofReal 2 := by
  have h2 : (1 / 2 : ℝ≥0∞) * ENNReal.ofReal 2 = 1 := by
    rw [ENNReal.ofReal_ofNat, one_div, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top]
  rw [h2]
  exact le_add_self

/-- For the two-point law, neither action is better on average (`E[x_b / x_a] = E[x_a / x_b] =
5 / 4`), so it falls in the case of the roots, and the only root in `[0, 1]` is `1 / 2`. -/
example : growthOptimalChoices twoPoint = {1 / 2} := by
  have h1 : ¬ ∫⁻ y, ENNReal.ofReal (y.2 / y.1) ∂twoPoint < 1 := by
    rw [lintegral_twoPoint, not_lt]
    norm_num only
    exact one_le_twoPoint_sum _
  have h2 : ¬ ∫⁻ y, ENNReal.ofReal (y.1 / y.2) ∂twoPoint < 1 := by
    rw [lintegral_twoPoint, not_lt, add_comm]
    norm_num only
    exact one_le_twoPoint_sum _
  have hval : ∀ c ∈ Icc (0 : ℝ) 1,
      ∫ y, (y.1 - y.2) / (c * y.1 + (1 - c) * y.2) ∂twoPoint =
        (1 - 2 * c) / (2 * (1 + c) * (2 - c)) := by
    intro c hc
    have hc1 : (1 + c) ≠ 0 := by linarith [hc.1]
    have hc2 : (2 - c) ≠ 0 := by linarith [hc.2]
    rw [integral_twoPoint]
    show ((2 : ℝ) - 1) / (c * 2 + (1 - c) * 1) / 2 + ((1 : ℝ) - 2) / (c * 1 + (1 - c) * 2) / 2 = _
    rw [show c * (2 : ℝ) + (1 - c) * 1 = 1 + c by ring,
      show c * (1 : ℝ) + (1 - c) * 2 = 2 - c by ring]
    field_simp
    ring
  rw [growthOptimalChoices, ite_eq_right h1, ite_eq_right h2]
  ext c
  simp only [mem_ofPred_eq, mem_singleton_iff]
  constructor
  · rintro ⟨hc, -, h0⟩
    rw [hval c hc, div_eq_zero_iff] at h0
    rcases h0 with h0 | h0
    · linarith
    · have : 0 < 2 * (1 + c) * (2 - c) :=
        mul_pos (mul_pos two_pos (by linarith [hc.1])) (by linarith [hc.2])
      linarith
  · rintro rfl
    refine ⟨⟨by norm_num, by norm_num⟩, integrable_twoPoint _, ?_⟩
    rw [hval _ ⟨by norm_num, by norm_num⟩]
    norm_num

/-! ### The companions on a point mass -/

/-- On a point mass with offspring numbers `(2, 1)`, the growth-optimal constant behavior is
`1` (`constant_maximizers_eq_growthOptimalChoices`). -/
example : {c ∈ Icc (0 : ℝ) 1 | IsMaxOn (fun c' => growthRate (Measure.dirac ()) (fun _ : Unit => ())
    (fun _ => (2 : ℝ)) (fun _ => 1) fun _ => c') (Icc 0 1) c} = {1} := by
  rw [constant_maximizers_eq_growthOptimalChoices measurable_const measurable_const
    (Eventually.of_forall fun _ => ⟨by norm_num, by norm_num⟩) (integrable_const _)
    (integrable_const _), Measure.map_const, measure_univ, one_smul]
  have h : ∫⁻ y, ENNReal.ofReal (y.2 / y.1) ∂(Measure.dirac ((2 : ℝ), (1 : ℝ))) < 1 := by
    rw [lintegral_dirac, ENNReal.ofReal_lt_one]
    norm_num
  rw [growthOptimalChoices, ite_eq_left h]

/-- On the same point mass, the constant behavior `1` is growth-optimal, so it maximizes the
conditional expected log fitness for almost every information (`isGrowthOptimal_iff_ae_isMaxOn`). -/
example : ∀ᵐ s ∂((Measure.dirac ()).map fun _ : Unit => ()), IsMaxOn (logFitnessIntegral
    (ProbabilityTheory.condDistrib (fun _ : Unit => ((2 : ℝ), (1 : ℝ))) (fun _ : Unit => ())
      (Measure.dirac ()) s)) (Icc 0 1) ((fun _ : Unit => (1 : ℝ)) s) := by
  refine (isGrowthOptimal_iff_ae_isMaxOn (xa := fun _ : Unit => (2 : ℝ)) (xb := fun _ => 1)
    measurable_const measurable_const measurable_const
    (Eventually.of_forall fun _ => ⟨by norm_num, by norm_num⟩) (integrable_const _)
    (integrable_const _) measurable_const fun _ => ⟨zero_le_one, le_rfl⟩).1 ?_
  intro g _ hg01
  simp only [growthRate, integral_dirac]
  have hg := hg01 ()
  apply Real.log_le_log
  · nlinarith [hg.1, hg.2]
  · nlinarith [hg.1, hg.2]

/-- A growth-optimal behavior exists on the same point mass (`exists_growth_optimal_behavior`). -/
example : ∃ f : Unit → ℝ, Measurable f ∧ (∀ s, f s ∈ Icc (0 : ℝ) 1) ∧
    ∀ g : Unit → ℝ, Measurable g → (∀ s, g s ∈ Icc (0 : ℝ) 1) →
      growthRate (Measure.dirac ()) id (fun _ => (2 : ℝ)) (fun _ => 1) g ≤
        growthRate (Measure.dirac ()) id (fun _ => (2 : ℝ)) (fun _ => 1) f :=
  exists_growth_optimal_behavior measurable_id measurable_const measurable_const
    (Eventually.of_forall fun _ => ⟨by norm_num, by norm_num⟩) (integrable_const _)
    (integrable_const _)

/-- With one generation of offspring numbers `(2, 1)`, the time-averaged maximizers form the
choice set of the point mass at `(2, 1)` (`time_averaged_maximizers`), which is `{1}`. -/
example : {c ∈ Icc (0 : ℝ) 1 | IsMaxOn (fun c' => (∑ _t ∈ Finset.range 1,
    ∫ _ : Unit, Real.log (c' * 2 + (1 - c') * 1) ∂(Measure.dirac ())) / ((1 : ℕ) : ℝ))
      (Icc 0 1) c} = {1} := by
  rw [(time_averaged_maximizers (Measure.dirac ()) (fun _ _ => (2 : ℝ)) (fun _ _ => 1)
    (fun _ => measurable_const) (fun _ => measurable_const)
    (fun _ => Eventually.of_forall fun _ => ⟨by norm_num, by norm_num⟩)
    (fun _ => integrable_const _) (fun _ => integrable_const _) 1 one_pos).2.1]
  simp only [Nat.cast_one, inv_one, one_smul, Finset.range_one, Finset.sum_singleton,
    Measure.map_const, measure_univ]
  have h : ∫⁻ y, ENNReal.ofReal (y.2 / y.1) ∂(Measure.dirac ((2 : ℝ), (1 : ℝ))) < 1 := by
    rw [lintegral_dirac, ENNReal.ofReal_lt_one]
    norm_num
  rw [growthOptimalChoices, ite_eq_left h]

end DomainsTest.Biology.Ecology.GrowthOptimalBehavior
