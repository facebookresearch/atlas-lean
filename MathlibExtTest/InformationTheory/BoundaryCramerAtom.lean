/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.BoundaryCramerAtom

open MeasureTheory ProbabilityTheory Set

example (μ : Measure Bool) [IsProbabilityMeasure μ] (hp : 0 < μ.real {true}) :
    let X : Bool → ℝ := fun b => if b = true then 1 else 0
    IsLUB ((fun t : ℝ => t - cgf X μ t) '' integrableExpSet X μ)
      (-Real.log (μ.real {true})) := by
  classical
  let X : Bool → ℝ := fun b => if b = true then 1 else 0
  change IsLUB ((fun t : ℝ => t - cgf X μ t) '' integrableExpSet X μ) _
  have hA : {b : Bool | X b = 1} = {true} := by
    ext b
    cases b <;> norm_num [X]
  have hB : ∀ᵐ b ∂μ, X b ≤ 1 :=
    ae_of_all _ fun b => by cases b <;> norm_num [X]
  have h := InformationTheory.boundary_cramer_atom
    (μ := μ) (X := X) (B := 1) Measurable.of_discrete hB
  have ha : 0 < μ.real {b | X b = 1} := by rwa [hA]
  simpa only [hA, mul_one] using (h.2.1 ha).2
