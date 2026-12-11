/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Distributions.GeometricCompletionTime
import Mathlib.Tactic.FieldSimp

/-!
# Parallel selection and blind search for a word

The retained sites have independent first-success times. Blind search instead redraws the whole
word independently in each round, which is a single target among `K ^ L` equally likely words.
-/

@[expose] public section

open ProbabilityTheory MeasureTheory Finset

namespace MolecularEvolution

/-- With `A ≥ 1` equally likely possibilities, the probability of matching one fixed target is
`1/A`, regarded as an element of the unit interval.

Sources: Wilf and Ewens, *There's plenty of time for evolution*, PNAS 107 (2010), 22454–22456,
§2 of arXiv:1010.5178. -/
noncomputable def uniformMatchChance (A : ℕ) (hA : 0 < A) : unitInterval :=
  ⟨(A : ℝ)⁻¹, inv_nonneg.mpr (by positivity), inv_le_one_of_one_le₀ (by exact_mod_cast hA)⟩

private theorem match_ne_zero (A : ℕ) (hA : 0 < A) : uniformMatchChance A hA ≠ 0 := by
  intro h
  have he := congrArg Subtype.val h
  change (A : ℝ)⁻¹ = 0 at he
  exact (inv_ne_zero (by positivity : (A : ℝ) ≠ 0)) he

/-- **Parallel selection versus blind whole-word search.** For a word of positive length `L`
and an alphabet of size `K ≥ 2`, independent geometric site waiting times with success chance
`1/K` have expected last first-success round at most `⌈K log L⌉ + K`. Independent blind draws of
the whole word instead have success chance `1/K^L` and mean first-success round exactly `K^L`.
Both waiting times count the successful round.

Sources: Wilf and Ewens, *There's plenty of time for evolution*, PNAS 107 (2010), 22454–22456,
arXiv:1010.5178, §§2–3. The explicit ceiling bound is derived here. -/
theorem parallelSelection_vs_blindSearch {K L : ℕ} (hK : 2 ≤ K) (hL : 0 < L) :
    let p := uniformMatchChance K (by omega)
    let b := uniformMatchChance (K ^ L) (pow_pos (by omega) _)
    (∫ w : Fin L → ℕ, (geometricCompletionTime w : ℝ) ∂Measure.pi fun _ => geometricMeasure p) ≤
        (⌈(K : ℝ) * Real.log L⌉₊ : ℝ) + K ∧
      (∫ w : Fin 1 → ℕ, (geometricCompletionTime w : ℝ) ∂Measure.pi fun _ => geometricMeasure b) =
        (K : ℝ) ^ L := by
  dsimp only
  constructor
  · have h := integral_geometricCompletionTime_le (match_ne_zero K (by omega)) hL
    simpa only [uniformMatchChance, div_inv_eq_mul, inv_inv, mul_comm (Real.log _)] using h
  · rw [integral_geometricCompletionTime (match_ne_zero _ _)]
    simp [uniformMatchChance]

end MolecularEvolution
