/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.Electronics.SchottkyShotNoise
import Mathlib.Tactic.NormNum

public section

/-!
# Tests for the Schottky shot-noise formula

Rectangular responses of heights one and two exercise unit and non-unit DC gain
with negative carrier charge, positive arrival rate, and positive memory.
-/

open MeasureTheory ProbabilityTheory Set
open MathlibExt.Probability.PoissonPointProcess
open scoped NNReal

namespace MathlibExtTest.Physics.SchottkyShotNoise

private noncomputable def box (a : ℝ) : ℝ → ℝ :=
  (Icc (0 : ℝ) 1).indicator (fun _ => a)

private theorem box_properties (a : ℝ) (ha : 0 < a) :
    Measurable (box a) ∧ (∀ u, 0 ≤ box a u) ∧
    (∀ u, u ∉ Icc 0 1 → box a u = 0) ∧
    IntegrableOn (box a) (Icc 0 1) ∧
    IntegrableOn (fun u => box a u ^ 2) (Icc 0 1) ∧
    (∫ u in Icc 0 1, box a u) = a ∧
    (∫ u in Icc 0 1, box a u ^ 2) = a ^ 2 := by
  have hvol : volume (Icc (0 : ℝ) 1) ≠ ⊤ := by
    rw [Real.volume_Icc]
    exact ENNReal.ofReal_ne_top
  have heq : EqOn (box a) (fun _ => a) (Icc 0 1) :=
    fun u hu => Set.indicator_of_mem hu _
  have heq2 : EqOn (fun u => box a u ^ 2) (fun _ => a ^ 2) (Icc 0 1) :=
    fun u hu => congrArg (fun x : ℝ => x ^ 2) (heq hu)
  refine ⟨measurable_const.indicator measurableSet_Icc,
    Set.indicator_nonneg (fun _ _ => ha.le),
    fun u hu => Set.indicator_of_notMem hu _,
    (integrableOn_const hvol : IntegrableOn (fun _ : ℝ => a) (Icc 0 1)).congr_fun
      heq.symm measurableSet_Icc,
    (integrableOn_const hvol : IntegrableOn (fun _ : ℝ => a ^ 2) (Icc 0 1)).congr_fun
      heq2.symm measurableSet_Icc, ?_, ?_⟩
  · rw [setIntegral_congr_fun measurableSet_Icc heq, setIntegral_const]
    simp [Measure.real, Real.volume_Icc]
  · rw [setIntegral_congr_fun measurableSet_Icc heq2, setIntegral_const]
    simp [Measure.real, Real.volume_Icc]

/-- Unit gain gives a negative mean and a strictly positive variance. -/
theorem unit_gain :
    let μ : Measure ℝ := (2 : ℝ≥0) • volume.restrict (Icc (1 : ℝ) 2)
    let P := poissonPointProcess μ
    let X : Measure ℝ → ℝ := fun η =>
      -∫ s, (Icc (0 : ℝ) 1).indicator (fun _ => (1 : ℝ)) (2 - s) ∂η
    Integrable X P ∧ MemLp X 2 P ∧ (∫ η, X η ∂P) = -2 ∧
      variance X P = 2 ∧ variance X P = 2 * (-1) * (-2) * (1 / 2) := by
  obtain ⟨hm, hn, hs, hi, hi2, hG, hG₂⟩ := box_properties 1 (by norm_num)
  have h := MathlibExt.Physics.schottky_shotNoise
    (q := -1) (r := 2) (t := 2) (T := 1) (by norm_num) (by norm_num) (by norm_num)
    (box 1) hm hn hs hi hi2 (by rw [hG]; norm_num)
  dsimp only at h
  have hunit := h.2.2.2.2 hG
  norm_num [hG, hG₂] at h hunit
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simpa only [box, neg_one_mul] using h.1.const_mul (-1)
  · simpa only [box] using h.2.1
  · simpa only [box] using hunit.1
  · simpa only [box] using h.2.2.2.1
  · norm_num
    simpa only [box] using hunit.2

/-- Doubling the response doubles the mean and quadruples the variance. -/
theorem nonunit_gain :
    let μ : Measure ℝ := (2 : ℝ≥0) • volume.restrict (Icc (1 : ℝ) 2)
    let P := poissonPointProcess μ
    let X : Measure ℝ → ℝ := fun η =>
      -∫ s, (Icc (0 : ℝ) 1).indicator (fun _ => (2 : ℝ)) (2 - s) ∂η
    (∫ u in Icc 0 1, (Icc (0 : ℝ) 1).indicator (fun _ => (2 : ℝ)) u) ≠ 1 ∧
      Integrable X P ∧ MemLp X 2 P ∧
      (∫ η, X η ∂P) = -4 ∧ variance X P = 8 := by
  obtain ⟨hm, hn, hs, hi, hi2, hG, hG₂⟩ := box_properties 2 (by norm_num)
  have h := MathlibExt.Physics.schottky_shotNoise
    (q := -1) (r := 2) (t := 2) (T := 1) (by norm_num) (by norm_num) (by norm_num)
    (box 2) hm hn hs hi hi2 (by rw [hG]; norm_num)
  dsimp only at h
  norm_num [hG, hG₂] at h
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · change (∫ u in Icc 0 1, box 2 u) ≠ 1
    rw [hG]
    norm_num
  · simpa only [box, neg_one_mul] using h.1.const_mul (-1)
  · simpa only [box] using h.2.1
  · simpa only [box] using h.2.2.1
  · simpa only [box] using h.2.2.2

end MathlibExtTest.Physics.SchottkyShotNoise
