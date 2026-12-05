/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.IdentDistrib

@[expose] public section

namespace WantedExt.Biology.TruncatedOrderEpistasisWanted

open MeasureTheory ProbabilityTheory
open scoped BigOperators

/-- A variant carries exactly this subset of the `L` mutations. -/
abbrev Variant (L : ℕ) := Finset (Fin L)

/-- Interactions of order at most `n`, including the empty subset for the intercept. -/
abbrev Interaction (L n : ℕ) := {S : Variant L // S.card ≤ n}

/-- Germline-relative binary mutation coding. -/
noncomputable def mutationIndicator (L : ℕ) (s : Variant L) (i : Fin L) : ℝ :=
  if i ∈ s then 1 else 0

/-- The order-`n` noiseless phenotype, with one coefficient per mutation subset. -/
noncomputable def interactionValue (L n : ℕ) (β : Variant L → ℝ) (s : Variant L) : ℝ :=
  ∑ S ∈ s.powerset.filter (fun S => S.card ≤ n), β S

/-- **Truncated-order epistasis model of a combinatorial binding-affinity landscape.**
There are `2^L` variants with binary indicators. Positive dissociation constants give
phenotypes `-log₁₀ KD`; `hModel` specifies an order `n ≤ L` interaction model with i.i.d.
errors (`hIndependent`, `hIdentical`), without Gaussian or moment assumptions. Products of
binary indicators select the mutation subsets present in a variant, with the empty subset
giving the intercept. Order one is additive. At order `L` there are `2^L` coefficients and
the noiseless phenotype map is a linear equivalence whose inverse is
`β S = ∑ T ⊆ S, (-1)^(|S| - |T|) * y T`.

In practice, each candidate order is fitted by ordinary least squares, and the order
maximizing the average per-fold held-out `R²` is selected. Each fold's score uses the response
mean within that held-out fold. This fitting and selection procedure is context for the model.

Source: A. M. Phillips et al., "Binding affinity landscapes constrain the evolution of
broadly neutralizing anti-influenza antibodies", eLife 10 (2021), e71393, Materials and
methods, "Linear interaction models", https://doi.org/10.7554/eLife.71393. -/
public theorem_wanted truncatedOrderEpistasis (L n : ℕ) (hn : n ≤ L)
    (Ω : Type*) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ε : Variant L → Ω → ℝ) (hIndependent : iIndepFun ε μ)
    (hIdentical : ∀ s t, IdentDistrib (ε s) (ε t) μ μ)
    (KD : Ω → Variant L → ℝ) (hKD : ∀ᵐ ω ∂μ, ∀ s, 0 < KD ω s)
    (β : Variant L → ℝ)
    (hModel : ∀ᵐ ω ∂μ, ∀ s,
      -Real.logb 10 (KD ω s) = interactionValue L n β s + ε s ω) :
    Fintype.card (Variant L) = 2 ^ L ∧
    (∀ s i, mutationIndicator L s i = 0 ∨ mutationIndicator L s i = 1) ∧
    (∀ᵐ ω ∂μ, ∀ s, -Real.logb 10 (KD ω s) =
      (∑ S : Interaction L n, β S.val * ∏ i ∈ S.val, mutationIndicator L s i) + ε s ω) ∧
    (∀ b : Variant L → ℝ, ∀ s,
      interactionValue L 1 b s = b ∅ + ∑ i, b {i} * mutationIndicator L s i) ∧
    Fintype.card (Interaction L L) = 2 ^ L ∧
    (∃ E : (Variant L → ℝ) ≃ₗ[ℝ] (Variant L → ℝ),
      (∀ b s, E b s = interactionValue L L b s) ∧
      (∀ y S, E.symm y S = ∑ T ∈ S.powerset, (-1 : ℝ) ^ (S.card - T.card) * y T))

end WantedExt.Biology.TruncatedOrderEpistasisWanted
