/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import all MathlibExt.Probability.Distributions.WicksellKibbleRatio
import Batteries.Tactic.OpenPrivate

/-! # A concrete asymmetric Wicksell–Kibble ratio law -/

open private joint_marginals_and_cross_moment
  from MathlibExt.Probability.Distributions.WicksellKibbleRatio

namespace MathlibExtTest.Probability.Distributions.WicksellKibbleRatio

open MeasureTheory ProbabilityTheory Set
open ProbabilityTheory.WicksellKibble
open scoped ENNReal

private noncomputable abbrev μ : Measure (ℝ × ℝ) :=
  volume.withDensity (jointPDF 1 2 3 (1 / 2))

example : IsProbabilityMeasure μ := by
  obtain ⟨_, hm, _, _⟩ := joint_marginals_and_cross_moment
    (α := 1) (p := 2) (q := 3) (ρ := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
    (by constructor <;> norm_num)
  change μ.map Prod.fst = gammaMeasure 1 2 at hm
  have : IsProbabilityMeasure (gammaMeasure 1 2) :=
    isProbabilityMeasure_gammaMeasure (by norm_num) (by norm_num)
  refine ⟨?_⟩
  rw [← Set.preimage_univ (f := (Prod.fst : ℝ × ℝ → ℝ)),
    ← Measure.map_apply measurable_fst MeasurableSet.univ, hm, measure_univ]

example : (∫⁻ z, ENNReal.ofReal (z.1 * z.2) ∂μ) = ENNReal.ofReal (1 / 4) := by
  have hm := (joint_marginals_and_cross_moment
    (α := 1) (p := 2) (q := 3) (ρ := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
    (by constructor <;> norm_num)).2.2.2
  convert hm using 1
  norm_num

example : μ.map (fun z => z.1 / (z.1 + z.2)) =
    volume.withDensity (fun b => ENNReal.ofReal (ratioPDFReal 1 (2 / 3) (1 / 2) b)) :=
  map_ratio_eq_withDensity (by norm_num) (by norm_num) (by norm_num) (by constructor <;> norm_num)

end MathlibExtTest.Probability.Distributions.WicksellKibbleRatio
