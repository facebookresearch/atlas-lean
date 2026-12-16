/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Phylogenetics.Tkf91Distance
import Mathlib.Tactic.NormNum

/-! # Tests for the TKF91 branch law and two-height estimation bound -/

open MeasureTheory ProbabilityTheory WantedExt.Biology.Tkf91DistanceWanted

-- One mortal link contributes exactly one site at time zero, regardless of the rates.
example (l μ : ℝ) : mortalDescendantLaw l μ 0 = Measure.dirac 1 := by
  have hgeom : geometricMeasure 1 = Measure.dirac 0 := by
    apply Measure.ext_iff_singleton.mpr
    intro n
    rw [geometricMeasure_singleton one_ne_zero]
    cases n <;> simp [Measure.dirac_apply' _ (measurableSet_singleton _), Set.indicator]
  simp [mortalDescendantLaw, tkfBeta, hgeom, Measure.map_dirac]

-- An empty root does not mean an empty leaf: the immortal link still contributes.
example (l μ t : ℝ) : lengthTransition l μ t 0 =
    geometricMeasure (Set.projIcc 0 1 zero_le_one (1 - l * tkfBeta l μ t)) := by
  simp [lengthTransition, Measure.map_fst_prod]

-- A prior with a third height still gives a strict upper bound on optimal success.
example : let prior : Measure ℝ := (1 / 4 : ENNReal) • Measure.dirac 1 +
      (1 / 4 : ENNReal) • Measure.dirac 2 + (1 / 2 : ENNReal) • Measure.dirac 3
    Filter.limsup (fun l : ℝ => ⨆ f, lengthEstimationSuccess l 1 prior f)
      (nhdsWithin 1 (Set.Ioo 0 1)) < 1 := by
  intro prior
  have hprob : IsProbabilityMeasure prior := by
    constructor
    norm_num [prior, add_apply, smul_apply, smul_eq_mul]
    apply (ENNReal.toReal_eq_one_iff _).mp
    norm_num [ENNReal.toReal_add]
  apply (tkf91_length_distance_impossibility 1 2 1 (by norm_num) (by norm_num) (by norm_num)).2
    prior hprob _ 1 2 (by norm_num)
  all_goals norm_num [prior, add_apply, smul_apply, smul_eq_mul, Measure.dirac_apply', Set.indicator]
