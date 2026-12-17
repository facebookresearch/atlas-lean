/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.TracingAttenuation
import Mathlib.Tactic.NormNum

/-! # Contact tracing: atoms, exponential delays and coefficient ordering -/

open MeasureTheory ProbabilityTheory Set
open WantedExt.Biology.TracingDelayWanted

-- At zero delay the analytic integrals still exist, even though the short-delay
-- mass condition in the branching-process problem excludes this atom.
example : forwardContribution (Measure.dirac 0) 6 2 = 3 / 2 ∧
    backwardContribution (Measure.dirac 0) 6 2 = 9 / 2 := by
  have h := tracing_integrals (Measure.dirac 0) 6 (by norm_num : (0 : ℝ) < 2)
  norm_num [setIntegral_dirac, untracedSurvival] at h ⊢
  exact h

-- Negative mass locations are outside the integration triangle.
example : forwardContribution (Measure.dirac (-1)) 6 2 = 0 ∧
    backwardContribution (Measure.dirac (-1)) 6 2 = 0 := by
  have h := tracing_integrals (Measure.dirac (-1)) 6 (by norm_num : (0 : ℝ) < 2)
  norm_num [setIntegral_dirac] at h
  exact h

-- Mean two, recovery rate three and R₀ = 2: the exponential factor is 1/7.
example : (1 / 2 : ℝ) * (backwardContribution (expMeasure (1 / 2)) 6 3 +
    forwardContribution (expMeasure (1 / 2)) 6 3) = 3 / 14 := by
  have h := (tracing_delay_factors 6 (1 / 2) (by norm_num : (0 : ℝ) < 3)
    (by norm_num : (0 : ℝ) < 2)).2
  norm_num [reductionCoefficient] at h ⊢
  exact h

example (β γ T p : ℝ) (hb : 0 < β) (hg : 0 < γ) (ht : 0 < T) (hp : 0 < p) :
    p * (backwardContribution (Measure.dirac T) β γ + forwardContribution (Measure.dirac T) β γ) <
    p * (backwardContribution (expMeasure (1 / T)) β γ +
      forwardContribution (expMeasure (1 / T)) β γ) := by
  obtain ⟨hd, he⟩ := tracing_delay_factors β p hg ht
  rw [hd, he]
  exact ((delay_attenuation hb hg p).1 T ht).2.2 hp

example (r d : ℝ) : reductionCoefficient 0 r d = 0 := by
  simp [reductionCoefficient]
