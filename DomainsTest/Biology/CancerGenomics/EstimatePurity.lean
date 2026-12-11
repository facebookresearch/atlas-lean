/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.CancerGenomics.EstimatePurity
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Tests for the ESTIMATE tumour purity calibration

The prediction is the published curve at the sum of the stromal and immune enrichment scores.
Two exact checks of the transcribed coefficients through the curve, at scores chosen
algebraically, and a small instance with four genes; none is a claim about the calibration data.
-/

open Finset Domains.Biology.Omics.SingleSampleEnrichment
open Domains.Biology.CancerGenomics.EstimatePurity

namespace DomainsTest.Biology.CancerGenomics.EstimatePurity

/-- The prediction is the published curve at the sum of the two enrichment scores. -/
example {ι : Type*} [Fintype ι] [DecidableEq ι] (r : ι → ℕ) (stromal immune : Finset ι) :
    predictedTumourPurity r stromal immune =
      Real.cos (0.6049872018 + 0.0001467884 *
        (enrichmentScore r stromal + enrichmentScore r immune)) :=
  rfl

/-- A score sum cancelling the intercept gives an angle of zero. -/
example {ι : Type*} [Fintype ι] [DecidableEq ι] (r : ι → ℕ) (stromal immune : Finset ι)
    (h : enrichmentScore r stromal + enrichmentScore r immune = -6049872018 / 1467884) :
    predictedTumourPurity r stromal immune = 1 := by
  rw [predictedTumourPurity, h]
  norm_num [Real.cos_zero]

/-- A score sum giving an angle of `π / 2` has cosine zero. -/
example {ι : Type*} [Fintype ι] [DecidableEq ι] (r : ι → ℕ) (stromal immune : Finset ι)
    (h : enrichmentScore r stromal + enrichmentScore r immune =
      (Real.pi * 5000000000 - 6049872018) / 1467884) :
    predictedTumourPurity r stromal immune = 0 := by
  rw [predictedTumourPurity, h,
    show 0.6049872018 + 0.0001467884 * ((Real.pi * 5000000000 - 6049872018) / 1467884) =
      Real.pi / 2 by ring, Real.cos_pi_div_two]

/-- The ranks `1, 2, 3, 4` of the genes `0, 1, 2, 3`. -/
private abbrev r₀ : Fin 4 → ℕ := ![1, 2, 3, 4]

/-- The score of a signature of `Fin 4` under the ranks `r`, computed from the definition. -/
private theorem score_eq (r : Fin 4 → ℕ) (S : Finset (Fin 4)) :
    enrichmentScore r S = ∑ k ∈ ({1, 2, 3, 4} : Finset ℕ),
      ((#{i ∈ S | r i ≤ k} : ℝ) / #S - (#{i ∈ Sᶜ | r i ≤ k} : ℝ) / #Sᶜ) := by
  rw [enrichmentScore, Fintype.card_fin, show Icc 1 4 = {1, 2, 3, 4} by decide]

/-- A small instance: the stromal signature `{0, 1}` at the top of the rank list scores `2`, the
immune signature `{2, 3}` at the bottom scores `-2`, and their sum `0` gives the curve's value
`cos 0.6049872018` at the score `0`. -/
example : predictedTumourPurity r₀ {0, 1} {2, 3} = Real.cos 0.6049872018 := by
  have h₁ : enrichmentScore r₀ {0, 1} = 2 := by
    rw [score_eq, show ({0, 1} : Finset (Fin 4))ᶜ = {2, 3} by decide]
    simp [Finset.filter_insert, Finset.filter_singleton]
    norm_num
  have h₂ : enrichmentScore r₀ {2, 3} = -2 := by
    rw [score_eq, show ({2, 3} : Finset (Fin 4))ᶜ = {0, 1} by decide]
    simp [Finset.filter_insert, Finset.filter_singleton]
    norm_num
  rw [predictedTumourPurity, h₁, h₂]
  norm_num

end DomainsTest.Biology.CancerGenomics.EstimatePurity
