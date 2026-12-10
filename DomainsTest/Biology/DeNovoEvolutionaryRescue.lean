/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/


module

import Domains.Biology.DeNovoEvolutionaryRescue

/-!
# Numerical regressions for evolutionary rescue from de novo mutations

The rescue formula, the closed-form total intensity, and the plasmid copy-number
comparison on a nondegenerate instance: wild-type abundance `100`, division rate `1`,
death rate `2`, mutation probability `1 / 2` and establishment probability `1 / 2`,
so the total intensity is `25`. Copy numbers `2` and `1` with common per-copy
mutation probability `1 / 4` and constant establishment probability `1 / 2` give a
strict rescue comparison. A second comparison uses copy-dependent establishment
probabilities `p 2 = 1 / 8` and `p 1 = 1 / 2`, so the larger copy number gives the
smaller `n * p n` and rescue is not more likely.

Sources: M. Santer and H. Uecker, "Evolutionary Rescue and Drug Resistance on Multicopy
Plasmids", Genetics 215 (2020), 847–868, "The Model", Equations 2–3,
https://doi.org/10.1534/genetics.119.303012.
H. A. Orr and R. L. Unckless, "Population extinction and the genetics of adaptation",
American Naturalist 172 (2008), 160–169, https://doi.org/10.1086/589460.
-/

namespace DomainsTest.Biology.DeNovoEvolutionaryRescue

open MeasureTheory ProbabilityTheory Set
open WantedExt.Biology.DeNovoEvolutionaryRescueWanted
open scoped NNReal

example (Ω : Type*) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (C C₁ C₂ : ℝ≥0 → Ω → ℕ) (p : ℕ → ℝ) (hp : ∀ n, p n = 1 / 2)
    (hprocess : IsRescueProcess P C 100 1 2 (1 / 2) (1 / 2))
    (hproc1 : IsRescueProcess P C₁ 100 1 2 ((1 / 4) * ((2 : ℕ) : ℝ)) (p 2))
    (hproc2 : IsRescueProcess P C₂ 100 1 2 ((1 / 4) * ((1 : ℕ) : ℝ)) (p 1)) :
    rescueProbability P C = 1 - Real.exp (-(∫ t in Ioi (0 : ℝ),
      successfulLineageIntensity 100 1 2 (1 / 2) (1 / 2) t)) ∧
    (∫ t in Ioi (0 : ℝ), successfulLineageIntensity 100 1 2 (1 / 2) (1 / 2) t) = 25 ∧
    rescueProbability P C = 1 - Real.exp (-25) ∧
    rescueProbability P C₁ > rescueProbability P C₂ := by
  have h := de_novo_evolutionary_rescue P C 100 1 2 (1 / 2) (1 / 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [mem_Icc])
    (by norm_num [mem_Icc]) hprocess
  have h25 : ((1 / 2 : ℝ) * 1 * 100 / (2 - 1) * (1 / 2)) = 25 := by norm_num
  have hint : (∫ t in Ioi (0 : ℝ),
      successfulLineageIntensity 100 1 2 (1 / 2) (1 / 2) t) = 25 := by
    have hv := h.2.1
    rw [h25] at hv
    exact hv
  have hrescue : rescueProbability P C = 1 - Real.exp (-25) := by
    have hc := h.2.2.1
    rw [h25] at hc
    exact hc
  have hcmp : rescueProbability P C₁ > rescueProbability P C₂ := by
    have hiff := h.2.2.2 (1 / 4) p 2 1 C₁ C₂ (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by rw [hp 2]; norm_num [mem_Icc])
      (by rw [hp 1]; norm_num [mem_Icc]) hproc1 hproc2
    apply hiff.mpr
    rw [hp 2, hp 1]
    norm_num
  exact ⟨h.1, hint, hrescue, hcmp⟩

example (Ω : Type*) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (C C₁ C₂ : ℝ≥0 → Ω → ℕ) (p : ℕ → ℝ) (hp2 : p 2 = 1 / 8) (hp1 : p 1 = 1 / 2)
    (hprocess : IsRescueProcess P C 100 1 2 (1 / 2) (1 / 2))
    (hproc1 : IsRescueProcess P C₁ 100 1 2 ((1 / 4) * ((2 : ℕ) : ℝ)) (p 2))
    (hproc2 : IsRescueProcess P C₂ 100 1 2 ((1 / 4) * ((1 : ℕ) : ℝ)) (p 1)) :
    ¬ rescueProbability P C₁ > rescueProbability P C₂ := by
  have h := de_novo_evolutionary_rescue P C 100 1 2 (1 / 2) (1 / 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [mem_Icc])
    (by norm_num [mem_Icc]) hprocess
  have hiff := h.2.2.2 (1 / 4) p 2 1 C₁ C₂ (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (by rw [hp2]; norm_num [mem_Icc]) (by rw [hp1]; norm_num [mem_Icc])
    hproc1 hproc2
  apply mt hiff.mp
  rw [hp2, hp1]
  norm_num

end DomainsTest.Biology.DeNovoEvolutionaryRescue
