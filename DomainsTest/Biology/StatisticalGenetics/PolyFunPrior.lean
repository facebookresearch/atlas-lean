/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.StatisticalGenetics.PolyFunPrior
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! # Tests of the point-normal measurability criterion -/

open MeasureTheory ProbabilityTheory
open MathlibExt.Biology.StatisticalGenetics.FineMapping
open scoped NNReal ENNReal

-- A positive weight forces a.e. measurability. The half-weight slab has variance three.
example {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Ω → ℝ) (hx : μ.map X = ((1 / 2 : ℝ≥0) : ℝ≥0∞) • gaussianReal 0 3 +
      ((1 - 1 / 2 : ℝ≥0) : ℝ≥0∞) • Measure.dirac 0) :
    μ.real {ω | X ω ≠ 0} = 1 / 2 ∧ variance X μ = 3 / 2 := by
  have h := (polyfun_iff_measurable_zero μ 1 (fun _ => X) (fun _ => 1 / 2) 3
    (by norm_num) (fun _ => hx)).mp (by intro i hi; norm_num at hi)
  obtain ⟨_, hp, hv⟩ := h.1 0
  norm_num at hp hv
  exact ⟨hp, by linarith⟩

-- Exercise both directions on a concrete zero-weight model.
example : variance (fun _ : ℝ => (0 : ℝ)) (Measure.dirac 0) = 0 := by
  have law := polyfun_iff_measurable_zero (Measure.dirac (0 : ℝ)) 1
    (fun _ _ => 0) (fun _ => 0) 2 (by norm_num) (by intro i; simp)
  have h := law.mp (fun _ _ => aemeasurable_const)
  have hm := law.mpr h 0 rfl
  obtain ⟨_, hp, hv⟩ := (law.mp (fun _ _ => hm)).1 0
  rw [hp, NNReal.coe_zero] at hv
  exact (div_eq_zero_iff.mp hv.symm).resolve_right (by norm_num)

-- With two full slabs and cancelling signed evidence, both denominators are zero.
example : ∃ w : PriorWeights (↥(Finset.univ : Finset (Fin 2))),
    (∀ i, w i = 1 / 2) ∧ ∀ i, pip w (fun j => if j.val = 0 then 1 else -1) i = 0 := by
  let μ := gaussianReal 0 2
  have h := (polyfun_iff_measurable_zero μ 2 (fun _ => id) (fun _ => 1) 2 (by norm_num)
    (by intro i; simp [μ])).mp (by intro i hi; norm_num at hi)
  have hp : μ.real {ω | id ω ≠ 0} = 1 := by simpa using (h.1 0).2.1
  obtain ⟨w, hw, _, post⟩ := h.2.1 Finset.univ (by rw [Finset.sum_const, hp]; norm_num)
  refine ⟨w, fun i => ?_, fun i => ?_⟩
  · rw [(hw i).1, Finset.sum_const, hp]
    norm_num
  rw [post, normalizedWeightedEvidence]
  rw [Finset.sum_coe_sort Finset.univ (fun j : Fin 2 =>
    variance id μ * (if j = 0 then 1 else -1))]
  simp [Fin.sum_univ_two]
