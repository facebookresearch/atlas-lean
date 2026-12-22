/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.PopulationDynamics.InvasionRateSubcommunities
import Mathlib.Tactic.NormNum

@[expose] public section

open Biology.PopulationDynamics MeasureTheory
open scoped NNReal

-- With no residents the relative boundary is empty, not the whole extinction face.
example {n : ℕ} (Y : Type*) : communityBoundary (n := n) Y ∅ = ∅ := by
  ext z
  simp [communityBoundary]

-- The all-zero state belongs to the relative interior of that face.
example {n : ℕ} {Y : Type*} (y : Y) : ((0 : Fin n → ℝ≥0), y) ∈ communityInterior Y ∅ := by
  simp [communityInterior]

-- Each of two component laws admits a positive-growth species, but their midpoint admits none.
-- This is why checking the extreme points is sufficient for outsiders, not for resident rescue.
private def growth (i z : Bool) : ℝ := if i = z then 1 else -2

example : (∀ z : Bool, ∃ i, 0 < invasionRate growth (Measure.dirac z) i) ∧
    (∀ i, invasionRate growth ((1 / 2 : ℝ≥0) • Measure.dirac false +
      (1 / 2 : ℝ≥0) • Measure.dirac true) i = -(1 / 2 : ℝ)) := by
  constructor
  · intro z
    exact ⟨z, by simp [invasionRate, growth]⟩
  · intro i
    have hf (b : Bool) : Integrable (growth i) (Measure.dirac b) := integrable_dirac (by simp)
    rw [invasionRate, integral_add_measure ((hf false).smul_measure_nnreal)
      ((hf true).smul_measure_nnreal), integral_smul_nnreal_measure, integral_smul_nnreal_measure]
    cases i <;> norm_num [growth, NNReal.smul_def]

-- On a two-point auxiliary space with the trivial σ-algebra, a singleton and its complement
-- can both have outer mass one. The constant kernel has just one stationary probability law.
private inductive Hidden where
  | left | right

private instance : MeasurableSpace Hidden := ⊥

private abbrev State := (Fin 1 → ℝ≥0) × Hidden

private def atZero (h : Hidden) : State := (0, h)

example : let μ := Measure.dirac (atZero .left)
    let κ := ProbabilityTheory.Kernel.const State μ
    let A : Set State := {z | z.2 = .left}
    μ A = 1 ∧ μ Aᶜ = 1 ∧ μ ∈ ergodicBoundaryLawsOn κ Set.univ ∧
      μ ∉ ergodicBoundaryLawsOn κ A := by
  dsimp only
  let μ := Measure.dirac (atZero .left)
  let κ := ProbabilityTheory.Kernel.const State μ
  let A : Set State := {z | z.2 = .left}
  have hdir : Measure.dirac Hidden.left = Measure.dirac Hidden.right := by
    apply Measure.ext
    intro s hs
    rcases MeasurableSpace.measurableSet_bot_iff.mp hs with rfl | rfl <;> simp
  have hm : Measurable atZero := measurable_const.prodMk measurable_id
  have heq : μ = Measure.dirac (atZero .right) := by
    simpa only [Measure.map_dirac' hm] using congrArg (Measure.map atZero) hdir
  have hAc : μ Aᶜ = 1 := by
    rw [heq]
    exact Measure.dirac_apply_of_mem (fun h : Hidden.right = .left => by cases h)
  have hstat : {ν : Measure State | IsProbabilityMeasure ν ∧ κ.Invariant ν} = {μ} := by
    ext ν
    constructor
    · rintro ⟨hν, hi⟩
      let _ := hν
      change ν.bind (fun _ => μ) = ν at hi
      simpa [Measure.bind_const] using hi.symm
    · rintro rfl
      refine ⟨inferInstance, ?_⟩
      change μ.bind (fun _ => μ) = μ
      simp [Measure.bind_const]
  refine ⟨Measure.dirac_apply_of_mem (by rfl), hAc, ?_, ?_⟩
  · refine ⟨?_, Measure.dirac_apply_of_mem (show ∃ i : Fin 1, (atZero .left).1 i = 0 from
      ⟨0, rfl⟩), by simp⟩
    change μ ∈ ({ν : Measure State | IsProbabilityMeasure ν ∧ κ.Invariant ν}).extremePoints _
    simp [hstat]
  · intro h
    have hz : μ Aᶜ = 0 := h.2.2
    exact one_ne_zero (hAc.symm.trans hz)
