/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Statistics.BernoulliSwitches

@[expose] public section

open MeasureTheory ProbabilityTheory unitInterval MathlibExt.Probability.Statistics

namespace MathlibExtTest.Probability.Statistics.BernoulliSwitches

/-- The pairs `(1/2, 1/2)` and `(1/4, 1)` have the same product `1/4`, so the light alone has the
same law under both. -/
example :
    bernoulliMeasure (1 : ℝ) 0 (⟨1 / 2, by norm_num, by norm_num⟩ : I) ∗ₘ
        bernoulliMeasure 1 0 (⟨1 / 2, by norm_num, by norm_num⟩ : I) =
      bernoulliMeasure (1 : ℝ) 0 (⟨1 / 4, by norm_num, by norm_num⟩ : I) ∗ₘ
        bernoulliMeasure 1 0 (1 : I) :=
  (bernoulliSwitches_identification.1 (⟨1 / 2, by norm_num, by norm_num⟩,
    ⟨1 / 2, by norm_num, by norm_num⟩) (⟨1 / 4, by norm_num, by norm_num⟩, 1)).2 (by norm_num)

/-- Adding the first switch to the record separates the same two pairs. -/
example :
    firstSwitchAndLightLaw (⟨1 / 2, by norm_num, by norm_num⟩, ⟨1 / 2, by norm_num, by norm_num⟩) ≠
      firstSwitchAndLightLaw (⟨1 / 4, by norm_num, by norm_num⟩, 1) := by
  intro h
  have := congrArg (fun θ : I × I => (θ.1 : ℝ))
    (bernoulliSwitches_identification.2.2.2.2.2.1 _ _ (by norm_num) h)
  norm_num at this

/-- With the first switch never on, the record is the point mass at `(0, 0)` whatever `q` is, so
`q = 0` and `q = 1` cannot be told apart. -/
example : firstSwitchAndLightLaw (0, 0) = firstSwitchAndLightLaw (0, 1) :=
  (bernoulliSwitches_identification.2.2.2.2.2.2.1 0).trans
    (bernoulliSwitches_identification.2.2.2.2.2.2.1 1).symm

/-- At `p = 1` the light is the second switch, and the record identifies the pair. -/
example (q q' : I) (h : firstSwitchAndLightLaw (1, q) = firstSwitchAndLightLaw (1, q')) :
    q = q' :=
  (congrArg Prod.snd (bernoulliSwitches_identification.2.2.2.2.2.1 (1, q) (1, q')
    (by norm_num) h)).symm

end MathlibExtTest.Probability.Statistics.BernoulliSwitches
