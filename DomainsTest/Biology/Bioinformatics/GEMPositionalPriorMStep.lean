/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Bioinformatics.GEMPositionalPriorMStep
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Two reads, three events, one eliminated event

With old mixture `(1/2, 1/4, 1/4)`, both reads have likelihood `1/2`. Their effective counts
are `(1, 1/2, 1/2)`. At sparseness `3/4`, pseudo-counts `(0, 1/4, 1/2)` put the second event
exactly at the cutoff and rescue the third, leaving equal mass on the first and third events.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace DomainsTest.Biology.Bioinformatics.GEMPositionalPriorMStep

open Domains.Biology.Bioinformatics.GEMPositionalPriorMStep
open Cslib.Bioinformatics.Regulatory MathlibExt.Probability.FiniteDist

private noncomputable def oldMix : Fin 3 → ℝ := ![1 / 2, 1 / 4, 1 / 4]

private noncomputable def spatial : Fin 2 → Fin 3 → ℝ := ![![1 / 2, 1, 0], ![1 / 2, 0, 1]]

private def motifs : Fin 3 → ℕ := ![0, 1, 2]

-- Several enriched hits in one sequence can map to the same event; count that sequence once.
example : motifSupportCount (Finset.univ : Finset (Fin 2)) (fun _ => Finset.univ)
    (![![2, 2], ![1, 2]] : Fin 2 → Fin 2 → Fin 3) = motifs := by
  funext m
  fin_cases m <;> decide

-- The negative Dirichlet kernel is unnormalized, even on the simplex.
example : priorKernel 2 (fun _ : Fin 2 => 1) (fun _ => 1 / 2) = 4 := by
  norm_num [priorKernel, Fin.prod_univ_two, Real.rpow_neg_one]

private noncomputable def α : Fin 3 → ℝ := positionalPseudoCount (3 / 4) (2 / 3) motifs

private theorem likelihood_half (n : Fin 2) : readLikelihood oldMix spatial n = 1 / 2 := by
  fin_cases n <;> norm_num [readLikelihood, oldMix, spatial, Fin.sum_univ_three]

example : readResponsibility oldMix spatial 0 = ![1 / 2, 1 / 2, 0] := by
  funext m
  simp only [readResponsibility_eq, likelihood_half]
  fin_cases m <;> norm_num [oldMix, spatial]

example (n : Fin 2) : IsDist (readResponsibility oldMix spatial n) := by
  apply isDist_readResponsibility
  · exact ⟨fun m => by fin_cases m <;> norm_num [oldMix], by norm_num [oldMix, Fin.sum_univ_three]⟩
  · intro i m
    fin_cases i <;> fin_cases m <;> norm_num [spatial]
  · rw [likelihood_half]
    norm_num

private theorem counts_eq : effectiveCount oldMix spatial = ![1, 1 / 2, 1 / 2] := by
  funext m
  simp only [effectiveCount, Fin.sum_univ_two, readResponsibility_eq, likelihood_half]
  fin_cases m <;> norm_num [oldMix, spatial]

example : ∑ m, effectiveCount oldMix spatial m = 2 := by
  apply sum_effectiveCount (R := Fin 2)
  intro n
  rw [likelihood_half]
  norm_num

private theorem alpha_eq : α = ![0, 1 / 4, 1 / 2] := by
  have hmax : Finset.univ.sup motifs = 2 := by decide
  funext m
  simp only [α, positionalPseudoCount, hmax]
  fin_cases m <;> norm_num [motifs]

example : positionalPseudoCount (3 / 4) (2 / 3) (fun _ : Fin 3 => 0) = 0 := by
  funext m
  simp [positionalPseudoCount]

private theorem update_eq : GPS.mStep (3 / 4) (effectiveCount oldMix spatial + α) =
    ![1 / 2, 0, 1 / 2] := by
  funext m
  rw [counts_eq, alpha_eq]
  fin_cases m <;> norm_num [GPS.mStep, GPS.survivorWeight, Fin.sum_univ_three]

-- Without the motif pseudo-count, the third event loses its mass as well.
example : GPS.mStep (3 / 4) (effectiveCount oldMix spatial) 2 = 0 := by
  rw [counts_eq]
  norm_num [GPS.mStep, GPS.survivorWeight, Fin.sum_univ_three]

-- Moving a quarter of the mass onto the eliminated event strictly decreases the objective.
example :
    let N := effectiveCount oldMix spatial
    let w := GPS.survivorWeight (3 / 4) (N + α)
    let Q := fun x : Fin 3 → ℝ => ∑ m ∈ Finset.univ.filter (fun j => 0 < w j), w m * Real.log (x m)
    Q ![1 / 4, 1 / 4, 1 / 2] < Q ![1 / 2, 0, 1 / 2] := by
  let x : Fin 3 → ℝ := ![1 / 4, 1 / 4, 1 / 2]
  have hα (m : Fin 3) : α m ∈ Set.Ico 0 (3 / 4) :=
    positionalPseudoCount_mem (by norm_num) (by constructor <;> norm_num) motifs m
  have hsurv : ∃ m, 3 / 4 - α m < effectiveCount oldMix spatial m :=
    ⟨0, by rw [counts_eq, alpha_eq]; norm_num⟩
  obtain ⟨_, _, _, _, _, hmax⟩ := positionalPriorMStep oldMix spatial (3 / 4) α hα hsurv
  have hx : IsDist x :=
    ⟨fun m => by fin_cases m <;> norm_num [x], by norm_num [x, Fin.sum_univ_three]⟩
  obtain ⟨hle, heq⟩ := hmax x hx (fun m _ => by fin_cases m <;> norm_num [x])
  rw [update_eq] at hle heq
  exact lt_of_le_of_ne hle fun h => by
    have h₁ := congrFun (heq.mp h) 1
    norm_num [x] at h₁

-- With no motif offset the third coefficient is negative: shrinking that event's probability
-- can take the untruncated objective above ten, even when every event retains positive mass.
example : ∃ x : Fin 3 → ℝ, IsDist x ∧ (∀ j, 0 < x j) ∧ x 2 < 1 / 100 ∧
    10 < ∑ j, (effectiveCount oldMix spatial j - 3 / 4) * Real.log (x j) := by
  simpa only [add_zero] using
    untruncated_unbounded (3 / 4) (fun _ => 0) (effectiveCount oldMix spatial) 2
      (by rw [counts_eq]; norm_num) 10 (ε := 1 / 100) (by norm_num)

end DomainsTest.Biology.Bioinformatics.GEMPositionalPriorMStep
