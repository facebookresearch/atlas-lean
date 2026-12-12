/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.ComputationalBiology.SyntenyIndex

/-!
# Numerical regressions for the chance-low synteny index bound

For neighbourhood half-size `k = 3`, genome size `n = 10`, symmetric-difference size
`s = 4` and level `δ = exp(-3)`, the singular probability is `p = 1/5`, the null mean is
`24/5`, the threshold is `lowThreshold = 9/5 > 0`, and the four conclusions hold: the
tail bound at `δ`, the neighbourhood-size corollary, the `a = 3` reparametrization
(`δ = exp(-a²/k)`) with its tail bound, and the strict decrease `exp(-4/3) < exp(-1/3)`.

Source: G. Sevillya, O. Adato, S. Snir, "Detecting horizontal gene transfer:
a probabilistic approach", BMC Genomics 21(Suppl 1) (2020) 106, Definitions and methods,
Lemma 1 (Eqs (1)–(5)) and Corollaries 1–2 (Eq (6)),
https://doi.org/10.1186/s12864-019-6395-5.
-/

namespace DomainsTest.Biology.SyntenyIndex

open MeasureTheory ProbabilityTheory
open WantedExt.Biology.SyntenyIndexWanted

example (Ω : Type*) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Z : Fin (2 * 3) → Ω → ℝ)
    (h_indep : iIndepFun Z μ)
    (hmeas : ∀ i, AEMeasurable (Z i) μ)
    (hZ : ∀ i, ∀ᵐ ω ∂μ, Z i ω ∈ Set.Icc (0 : ℝ) 1)
    (hmean : ∀ i, μ[Z i] = singularProb 4 10) :
    (singularProb 4 10 = 1 / 5) ∧
    (lowThreshold 3 10 4 (Real.exp (-3)) = 9 / 5) ∧
    (0 < lowThreshold 3 10 4 (Real.exp (-3))) ∧
    (μ.real {ω | syntenyIndex 3 Z ω < lowThreshold 3 10 4 (Real.exp (-3))} ≤
      Real.exp (-3)) ∧
    ((-Real.log (Real.exp (-3))) / (4 * (1 - singularProb 4 10) ^ 2) ≤ (3 : ℝ)) ∧
    (lowThreshold 3 10 4 (Real.exp (-((3 : ℝ) ^ 2) / (3 : ℝ))) = 9 / 5) ∧
    (μ.real {ω | syntenyIndex 3 Z ω < 2 * (3 : ℝ) * (1 - singularProb 4 10) - 3} ≤
      Real.exp (-((3 : ℝ) ^ 2) / (3 : ℝ))) ∧
    (Real.exp (-((2 : ℝ) ^ 2) / (3 : ℝ)) < Real.exp (-((1 : ℝ) ^ 2) / (3 : ℝ))) := by
  have hp : singularProb 4 10 = 1 / 5 := by
    unfold singularProb
    norm_num
  have hδ0 : (0 : ℝ) < Real.exp (-3) := Real.exp_pos _
  have hδ1 : Real.exp (-3) < 1 := by
    rw [Real.exp_lt_one_iff]
    norm_num
  have hlog3 : Real.log (Real.exp (-3 : ℝ)) = -3 := Real.log_exp _
  have hthr : lowThreshold 3 10 4 (Real.exp (-3)) = 9 / 5 := by
    have hsqrt9 : Real.sqrt ((-(3 : ℝ)) * -3) = 3 := by
      have h9 : ((-(3 : ℝ)) * -3) = (3 : ℝ) ^ 2 := by norm_num
      rw [h9, Real.sqrt_sq (by norm_num)]
    unfold lowThreshold
    rw [hlog3]
    simp only [Nat.cast_ofNat]
    rw [hsqrt9]
    norm_num
  have hpos : 0 < lowThreshold 3 10 4 (Real.exp (-3)) := by
    rw [hthr]
    norm_num
  have hthm := synteny_lowTail_le (Ω := Ω) (μ := μ) 3 10 4 (Real.exp (-3)) Z
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hδ0 hδ1
    h_indep hmeas hZ hmean
  obtain ⟨hc1, hc2, hc3, hc4⟩ := hthm
  have h5 : (-Real.log (Real.exp (-3))) / (4 * (1 - singularProb 4 10) ^ 2) ≤
      (3 : ℝ) := by
    have h := hc2 hpos
    have e : ((3 : ℕ) : ℝ) = (3 : ℝ) := by norm_num
    rw [e] at h
    exact h
  have h6 : lowThreshold 3 10 4 (Real.exp (-((3 : ℝ) ^ 2) / (3 : ℝ))) = 9 / 5 := by
    have h33 := (hc3 3 (by norm_num)).1
    have hcast : (-((3 : ℝ) ^ 2) / (3 : ℝ)) = (-((3 : ℝ) ^ 2) / ((3 : ℕ) : ℝ)) := by
      norm_num
    rw [hcast, h33, hp]
    norm_num
  have h7 : μ.real {ω | syntenyIndex 3 Z ω < 2 * (3 : ℝ) * (1 - singularProb 4 10) - 3} ≤
      Real.exp (-((3 : ℝ) ^ 2) / (3 : ℝ)) := by
    have h33 := (hc3 3 (by norm_num)).2
    have hcast : (-((3 : ℝ) ^ 2) / (3 : ℝ)) = (-((3 : ℝ) ^ 2) / ((3 : ℕ) : ℝ)) := by
      norm_num
    have hcast2 : (2 : ℝ) * (3 : ℝ) * (1 - singularProb 4 10) - (3 : ℝ) =
        2 * ((3 : ℕ) : ℝ) * (1 - singularProb 4 10) - 3 := by
      norm_num
    rw [hcast, hcast2]
    exact h33
  have h8 : Real.exp (-((2 : ℝ) ^ 2) / (3 : ℝ)) <
      Real.exp (-((1 : ℝ) ^ 2) / (3 : ℝ)) := by
    have h := hc4 1 2 (by norm_num) (by norm_num)
    have e1 : (-((2 : ℝ) ^ 2) / (3 : ℝ)) = (-((2 : ℝ) ^ 2) / ((3 : ℕ) : ℝ)) := by
      norm_num
    have e2 : (-((1 : ℝ) ^ 2) / (3 : ℝ)) = (-((1 : ℝ) ^ 2) / ((3 : ℕ) : ℝ)) := by
      norm_num
    rw [e1, e2]
    exact h
  exact ⟨hp, hthr, hpos, hc1, h5, h6, h7, h8⟩

end DomainsTest.Biology.SyntenyIndex
