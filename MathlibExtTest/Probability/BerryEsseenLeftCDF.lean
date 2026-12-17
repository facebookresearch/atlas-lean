/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.BerryEsseenConstant
import MathlibExt.Probability.BerryEsseenLeftCDF

open MeasureTheory ProbabilityTheory BerryEsseenModel BerryEsseenConstant

-- A standardized atomic law: the strict and non-strict CDFs differ at its atoms.
example : sSup (Set.range (fun x : ℝ ↦
    |symmetricBernoulliLaw.real (Set.Iio x) - normalCDF x|)) =
      kolmogorovError symmetricBernoulliLaw ⟨1, by decide⟩ := by
  have h := BerryEsseenWanted.leftRightCDFErrorEquivalence_holds
    symmetricBernoulliLaw symmetricBernoulli_isStandardized ⟨1, by decide⟩
  simpa only [normalizedLaw_one symmetricBernoulli_isStandardized] using h

-- The Dirac mass at 1 is a probability law with nonzero mean.
example : ¬ IsStandardizedLaw (Measure.dirac (1 : ℝ)) := by
  intro h
  simpa using h.mean_zero

example (n : ℕ+) : sSup (Set.range (fun x : ℝ ↦
    |(normalizedLaw (Measure.dirac (1 : ℝ)) n).real (Set.Iio x) - normalCDF x|)) =
      kolmogorovError (Measure.dirac (1 : ℝ)) n :=
  BerryEsseenWanted.leftRightCDFErrorEquivalence_of_isProbabilityMeasure
    (μ := Measure.dirac (1 : ℝ)) n

-- The old proposition and its named law and sample-size arguments remain available.
example : BerryEsseenWanted.leftRightCDFErrorEquivalence :=
  BerryEsseenWanted.leftRightCDFErrorEquivalence_holds

example (n : ℕ+) : sSup (Set.range (fun x : ℝ ↦
    |(normalizedLaw symmetricBernoulliLaw n).real (Set.Iio x) - normalCDF x|)) =
      kolmogorovError symmetricBernoulliLaw n :=
  BerryEsseenWanted.leftRightCDFErrorEquivalence_holds
    (μ := symmetricBernoulliLaw) symmetricBernoulli_isStandardized (n := n)
