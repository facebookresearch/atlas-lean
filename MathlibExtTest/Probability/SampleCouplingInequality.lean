/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Probability.SampleCouplingInequality
import Mathlib.Probability.Distributions.Geometric

/-! # Coupling a geometric draw with a modification at zero -/

open MeasureTheory ProbabilityTheory MathlibExt.Probability
open MathlibExt.Probability.TotalVariationCoupling
open MathlibExt.Probability.TotalVariationDistance (totalVariationDist)
open scoped ENNReal

private noncomputable def half : unitInterval := ⟨1 / 2, by constructor <;> norm_num⟩
private noncomputable abbrev geo := (geometricMeasure half).toPMF

private lemma mass_zero : geo.toOuterMeasure {0} = ENNReal.ofReal (1 / 2) := by
  rw [PMF.toOuterMeasure_apply_singleton, Measure.toPMF_apply, geometricMeasure_singleton]
  · simp [half]
  · intro h
    have := congrArg Subtype.val h
    norm_num [half] at this

-- A constant Boolean output and a zero-test disagree exactly on the first atom of an
-- infinite-support distribution. The bound uses the mass of that atom, not a unit bound.
example : MarkovMixing.tvDist (fun b ↦ ((geo.map (fun _ ↦ false)) b).toReal)
    (fun b ↦ ((geo.map (fun k ↦ decide (k = 0))) b).toReal) ≤ 1 / 2 := by
  have h := (sample_coupling_inequality geo).1 (fun _ ↦ false) (fun k ↦ decide (k = 0))
  have hd : {k : ℕ | false ≠ decide (k = 0)} = {0} := by ext k; simp
  rw [hd, mass_zero, ENNReal.toReal_ofReal (by norm_num)] at h
  exact h

-- On ℕ itself, move only the atom at zero to one. The same witness controls *all* events
-- and the statistical distance, without requiring a finite output type.
example : let q := geo.map (fun k ↦ max 1 k)
    (∀ S, geo.toOuterMeasure S ≤ q.toOuterMeasure S + ENNReal.ofReal (1 / 2)) ∧
      ENNReal.ofReal (totalVariationDist geo.toMeasure q.toMeasure) ≤ ENNReal.ofReal (1 / 2) := by
  intro q
  apply (sample_coupling_inequality.{0, 0} geo).2
  let pair (k : ℕ) := (k, max 1 k)
  refine coupledWithin_iff.mpr ⟨geo.map pair, ?_, ?_, ?_⟩
  · exact (PMF.map_comp _ _ _).trans (PMF.map_id _)
  · exact PMF.map_comp _ _ _
  · have hd : pair ⁻¹' {z | z.1 ≠ z.2} = {0} := by
      ext k; change k ≠ max 1 k ↔ k = 0; omega
    rw [PMF.toOuterMeasure_map_apply, hd, mass_zero]
