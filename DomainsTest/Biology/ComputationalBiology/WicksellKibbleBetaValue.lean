/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.ComputationalBiology.WicksellKibbleBetaValue
import Mathlib.Probability.Moments.Covariance

/-!
# Asymmetric-rate regression for the methylation beta-value law

Specialize to unequal rates and positive correlation. The same joint-law hypothesis must give
both ordered marginals and a beta-value law with the first rate divided by the second, not its
reciprocal.
-/

namespace DomainsTest.Biology.ComputationalBiology.WicksellKibbleBetaValue

open MeasureTheory ProbabilityTheory
open ProbabilityTheory.WicksellKibble (jointPDF ratioPDFReal)
open WantedExt.Biology.WicksellKibbleBetaValueWanted
open scoped ENNReal

example {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (M U : Ω → ℝ)
    (h : HasLaw (fun z => (M z, U z)) (volume.withDensity (jointPDF 1 2 3 (1 / 2))) P) :
    HasLaw M (gammaMeasure 1 2) P ∧ HasLaw U (gammaMeasure 1 3) P ∧
      covariance M U P / Real.sqrt (variance M P * variance U P) = 1 / 2 ∧
      HasLaw (fun z => M z / (M z + U z))
        (volume.withDensity fun b => ENNReal.ofReal (ratioPDFReal 1 (2 / 3) (1 / 2) b)) P ∧
      (∫ z, U z ∂P) / (∫ z, M z ∂P) = 2 / 3 := by
  obtain ⟨_, hM, hU, hcorr, hratio, hmean⟩ :=
    betaValue_hasLaw P M U 1 2 3 (1 / 2) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) h
  exact ⟨hM, hU, hcorr, hratio, hmean.symm⟩

end DomainsTest.Biology.ComputationalBiology.WicksellKibbleBetaValue
