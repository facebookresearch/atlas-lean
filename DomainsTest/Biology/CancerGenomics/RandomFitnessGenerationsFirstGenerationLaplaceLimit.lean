/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.CancerGenomics.RandomFitnessGenerationsFirstGenerationLaplaceLimit

/-! # Tests for the stable first-generation limit -/

open MeasureTheory Real Set
open Domains.Biology.CancerGenomics.RandomFitnessGenerations
open MathlibExt.Probability
open WantedExt.Biology.CancerGenomics.RandomFitnessGenerationsWanted

-- A uniform fitness increment and positive death rate give a limit of index one half.
example : ∃ V : Measure ℝ, IsProbabilityMeasure V ∧ V (Iio 0) = 0 ∧
    StableDistribution.IsStable V (1 / 2) ∧
    (∫ v, exp (-v) ∂V) = exp (-(firstConst 1 2 1 1)) := by
  have h := firstGeneration_laplace_limit (V₀ := 1) (a₀ := 2) (d₀ := 1) (u₁ := 1)
    (b := 1) (G := 1) (g := fun _ => 1) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) measurable_const (fun _ _ => ⟨zero_le_one, le_rfl⟩)
    continuousWithinAt_const (by norm_num)
  obtain ⟨V, hV, hV₀, hLaplace, _, hstable, _⟩ := h.2
  refine ⟨V, hV, hV₀, ?_, ?_⟩
  · convert hstable using 1
    norm_num
  · simpa only [one_mul, Real.one_rpow, show (2 : ℝ) - 1 = 1 by norm_num] using
      hLaplace 1 zero_le_one
