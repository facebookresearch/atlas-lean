/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.StrictlyPositiveEigenfunctional

open MeasureTheory
open WantedExt.Biology.Epidemiology.NextGenerationOperatorWanted
open Domains.Biology.Epidemiology.NextGenerationOperator
open WantedExt.Biology.StrictlyPositiveEigenfunctionalWanted

-- The former Wanted name imports as an actual theorem with all the original hypotheses.
example {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [SigmaFinite μ]
    (K : Lp ℝ 1 μ →L[ℝ] Lp ℝ 1 μ)
    (hpos : IsPositive K) (hcompact : IsCompactOperator K)
    (hirr : IsIdealIrreducible K) (hr : 0 < generationGrowth K) :
    ∃ ψ : Lp ℝ ⊤ μ, (∀ᵐ ω ∂μ, 0 < ψ ω) ∧
      ∀ φ : Lp ℝ 1 μ,
        (∫ ω, ψ ω * (K φ) ω ∂μ) = generationGrowth K * ∫ ω, ψ ω * φ ω ∂μ :=
  exists_strictly_positive_eigenfunctional μ K hpos hcompact hirr hr
