/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Neuroscience.TwoAlternativeForcedChoice

open MeasureTheory ProbabilityTheory
open Domains.Biology.Neuroscience.TwoAlternativeForcedChoice

namespace DomainsTest.Biology.TwoAlternativeForcedChoice

/-- Noise coordinate of the concrete `N(0, 1) × N(1, 1)` instance. -/
private theorem testNoise : HasLaw (fun ω : ℝ × ℝ => ω.1) (gaussianReal (0 : ℝ) 1)
    ((gaussianReal (0 : ℝ) 1).prod (gaussianReal (1 : ℝ) 1)) := by
  refine ⟨measurable_fst.aemeasurable, ?_⟩
  rw [Measure.map_fst_prod]
  simp

/-- Signal coordinate of the concrete `N(0, 1) × N(1, 1)` instance. -/
private theorem testSignal : HasLaw (fun ω : ℝ × ℝ => ω.2) (gaussianReal (1 : ℝ) 1)
    ((gaussianReal (0 : ℝ) 1).prod (gaussianReal (1 : ℝ) 1)) := by
  refine ⟨measurable_snd.aemeasurable, ?_⟩
  rw [Measure.map_snd_prod]
  simp

/-- The two coordinates are independent. -/
private theorem testIndep : IndepFun (fun ω : ℝ × ℝ => ω.1) (fun ω : ℝ × ℝ => ω.2)
    ((gaussianReal (0 : ℝ) 1).prod (gaussianReal (1 : ℝ) 1)) :=
  indepFun_prod measurable_id measurable_id

-- Signal in the first interval: proportion correct is Φ(1/√2).
example : ((gaussianReal (0 : ℝ) 1).prod (gaussianReal (1 : ℝ) 1)).real
    {ω : ℝ × ℝ | ω.1 < ω.2} = BerryEsseenModel.normalCDF (1 / Real.sqrt 2) :=
  (proportionCorrect_eq_normalCDF _ _ _ 1 testNoise testSignal testIndep true).1

-- Signal in the second interval: the same proportion correct.
example : ((gaussianReal (0 : ℝ) 1).prod (gaussianReal (1 : ℝ) 1)).real
    {ω : ℝ × ℝ | ω.1 < ω.2} = BerryEsseenModel.normalCDF (1 / Real.sqrt 2) :=
  (proportionCorrect_eq_normalCDF _ _ _ 1 testNoise testSignal testIndep false).1

-- The concrete proportion correct lies strictly inside (0, 1).
example : ((gaussianReal (0 : ℝ) 1).prod (gaussianReal (1 : ℝ) 1)).real
    {ω : ℝ × ℝ | ω.1 < ω.2} ∈ Set.Ioo (0 : ℝ) 1 :=
  (proportionCorrect_eq_normalCDF _ _ _ 1 testNoise testSignal testIndep true).2.1

-- Quantile inversion recovers d' = 1 from the concrete proportion correct.
example : (1 : ℝ) = Real.sqrt 2 * cdfQuantile (gaussianReal (0 : ℝ) 1)
    (((gaussianReal (0 : ℝ) 1).prod (gaussianReal (1 : ℝ) 1)).real {ω : ℝ × ℝ | ω.1 < ω.2}) :=
  (proportionCorrect_eq_normalCDF _ _ _ 1 testNoise testSignal testIndep false).2.2.1

-- Ties have probability zero with the signal first.
example : ((gaussianReal (0 : ℝ) 1).prod (gaussianReal (1 : ℝ) 1)) {ω : ℝ × ℝ | ω.2 = ω.1} = 0 :=
  (proportionCorrect_eq_normalCDF _ _ _ 1 testNoise testSignal testIndep true).2.2.2

-- Ties have probability zero with the signal second.
example : ((gaussianReal (0 : ℝ) 1).prod (gaussianReal (1 : ℝ) 1)) {ω : ℝ × ℝ | ω.1 = ω.2} = 0 :=
  (proportionCorrect_eq_normalCDF _ _ _ 1 testNoise testSignal testIndep false).2.2.2

end DomainsTest.Biology.TwoAlternativeForcedChoice
