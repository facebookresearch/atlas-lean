/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Epidemiology.NextGenerationOperator
public import Mathlib.Analysis.Normed.Operator.Compact.Basic

/-! # Strictly positive eigenfunctional of an irreducible compact positive operator -/

@[expose] public section

namespace WantedExt.Biology.StrictlyPositiveEigenfunctionalWanted

open MeasureTheory
open WantedExt.Biology.Epidemiology.NextGenerationOperatorWanted
open Domains.Biology.Epidemiology.NextGenerationOperator

/-- For a σ-finite measure `μ`, a positive, compact, ideal-irreducible bounded real operator
`K` on `L¹(Ω, μ)` with positive spectral radius `R₀ = generationGrowth K` has a strictly
positive eigenfunctional for `R₀`. Its density is a single `ψ ∈ L∞(Ω, μ)`, positive
`μ`-almost everywhere, satisfying `∫ ψ · Kφ dμ = R₀ · ∫ ψ · φ dμ` for every `φ ∈ L¹(Ω, μ)`.

Source: H. H. Schaefer, *Banach Lattices and Positive Operators*, Springer, Berlin (1974),
§V.5. -/
public theorem_wanted exists_strictly_positive_eigenfunctional
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [SigmaFinite μ]
    (K : Lp ℝ 1 μ →L[ℝ] Lp ℝ 1 μ)
    (hpos : IsPositive K) (hcompact : IsCompactOperator K)
    (hirr : IsIdealIrreducible K) (hr : 0 < generationGrowth K) :
    ∃ ψ : Lp ℝ ⊤ μ, (∀ᵐ ω ∂μ, 0 < ψ ω) ∧
      ∀ φ : Lp ℝ 1 μ,
        (∫ ω, ψ ω * (K φ) ω ∂μ) = generationGrowth K * ∫ ω, ψ ω * φ ω ∂μ

end WantedExt.Biology.StrictlyPositiveEigenfunctionalWanted
