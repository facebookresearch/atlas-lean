/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.IdentDistrib

@[expose] public section

namespace Domains.Biology.PopulationGenetics.TruncatedOrderEpistasis

open MeasureTheory ProbabilityTheory
open scoped BigOperators

/-- A variant, identified with the set `s ⊆ {0, …, L - 1}` of the `L` mutations it carries
(a finite subset of `Fin L`). -/
abbrev Variant (L : ℕ) := Finset (Fin L)

/-- The interactions of order at most `n`: the sets `S ⊆ {0, …, L - 1}` with `|S| ≤ n`, the empty
set (the intercept) included. -/
abbrev Interaction (L n : ℕ) := {S : Variant L // S.card ≤ n}

/-- The germline-relative mutation indicator `x_i(s)` of mutation `i` in variant `s`: `1` if
`i ∈ s` and `0` otherwise. -/
noncomputable def mutationIndicator (L : ℕ) (s : Variant L) (i : Fin L) : ℝ :=
  if i ∈ s then 1 else 0

/-- The order-`n` noiseless phenotype `∑_{S ⊆ s, |S| ≤ n} β_S` of variant `s`, for coefficients
`β_S` indexed by the sets of mutations. -/
noncomputable def interactionValue (L n : ℕ) (β : Variant L → ℝ) (s : Variant L) : ℝ :=
  ∑ S ∈ s.powerset.filter (fun S => S.card ≤ n), β S

/-- **Truncated-order epistasis model of a combinatorial binding-affinity landscape.** For
`L` mutations, variants `s ⊆ {0, …, L - 1}`, an order `n ≤ L`, coefficients `β_S` indexed by the
sets of mutations and a probability measure `μ`, the dissociation constants `K_D(s) > 0` and the
errors `ε_s` follow the interaction model of order `n`: almost surely, for every variant `s`,
`-log₁₀ K_D(s) = ∑_{S ⊆ s, |S| ≤ n} β_S + ε_s`, that is
`β_∅ + ∑_i β_i x_i(s) + ∑_{i < j} β_{ij} x_i(s) x_j(s) + ⋯` up to order `n`, with independent,
identically distributed errors `ε_s` (no Gaussian or moment assumption). For `n = 1` this is the
additive model.

Source: A. M. Phillips et al., "Binding affinity landscapes constrain the evolution of
broadly neutralizing anti-influenza antibodies", eLife 10 (2021), e71393, Materials and
methods, "Linear interaction models", https://doi.org/10.7554/eLife.71393. -/
def IsTruncatedOrderEpistasisModel (L n : ℕ) {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (ε : Variant L → Ω → ℝ) (KD : Ω → Variant L → ℝ) (β : Variant L → ℝ) : Prop :=
  n ≤ L ∧ IsProbabilityMeasure μ ∧ iIndepFun ε μ ∧ (∀ s t, IdentDistrib (ε s) (ε t) μ μ) ∧
    (∀ᵐ ω ∂μ, ∀ s, 0 < KD ω s) ∧
    ∀ᵐ ω ∂μ, ∀ s, -Real.logb 10 (KD ω s) = interactionValue L n β s + ε s ω

end Domains.Biology.PopulationGenetics.TruncatedOrderEpistasis
