/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Bioinformatics.DrugInducedResistanceModel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for sensitive-cell exposure and constant-dose observations
-/

@[expose] public section

set_option linter.mathlibStandardSet true

namespace DomainsTest.Biology.Bioinformatics.DrugInducedResistanceModel

open Domains.Biology.CancerGenomics.InducedDrugResistance
open Domains.Biology.Bioinformatics.DrugInducedResistanceModel Filter Set Topology

local notation "P" => (⟨1 / 8, 1 / 4, 1 / 2, 1 / 2⟩ : Params)

private theorem admissible : Params.Admissible P := by norm_num [Params.Admissible]

private theorem dose : IsDose 1 (fun _ => 1) :=
  ⟨measurable_const, fun _ _ => ⟨zero_le_one, le_rfl⟩⟩

-- A positive purely sensitive tumour under unit dose: spontaneous and induced conversion
-- both contribute to the resistant compartment, not to the total rate.
example : fieldR P 1 (1 / 2) 0 = 3 / 16 ∧ fieldS P 1 (1 / 2) 0 = -3 / 16 := by
  norm_num [fieldR, fieldS]

-- Removing induction does not remove spontaneous conversion, nor sensitive-cell killing.
example : fieldR { P with α := 0 } 1 (1 / 2) 0 = 1 / 16 ∧
    fieldS { P with α := 0 } 1 (1 / 2) 0 = -1 / 16 := by
  norm_num [fieldR, fieldS]

-- At carrying capacity a unit dose removes sensitive cells at the cytotoxic rate,
-- regardless of how much of the tumour is simultaneously converting to resistance.
example : fieldS P 1 (1 / 4) (3 / 4) + fieldR P 1 (1 / 4) (3 / 4) = -1 / 8 := by
  rw [volume_rate]
  norm_num

example : fieldR P 0 (1 / 2) 0 ≠ fieldR P 1 (1 / 2) 0 := by
  intro heq
  have ha := (resistant_rates_eq_iff_no_induction P 0 (by norm_num : (0 : ℝ) ≠ 1)
    (by norm_num : (0 : ℝ) < 1 / 2)).mp heq
  norm_num at ha

-- Existence is part of the test, rather than an assumption about a hypothetical trajectory.
example : ∃ S R : ℝ → ℝ, IsSolution P (fun _ => 1) (1 / 2) (1 / 4) S R ∧
    (∀ t, 0 ≤ t → (S t, R t) ∈ triangle) ∧ Tendsto (fun t => (S t, R t)) atTop (𝓝 (0, 1)) ∧
    R 1 ≤ R 3 ∧ (1 / 8) * (∫ t in (1 : ℝ)..3, S t) ≤ R 3 - R 1 ∧
    ∃ L : ℝ, Tendsto (fun t => ∫ z in (0 : ℝ)..t, S z) atTop (𝓝 L) ∧ L ≤ 6 := by
  have h₀ : ((1 / 2 : ℝ), (1 / 4 : ℝ)) ∈ triangle := by norm_num [triangle]
  obtain ⟨hex, _, hinv⟩ := exists_unique_solution admissible dose h₀
  obtain ⟨S, R, hx⟩ := hex
  refine ⟨S, R, hx, hinv S R hx, tendsto_resistant admissible dose h₀ (by norm_num) hx,
    resistant_monotoneOn admissible dose h₀ hx (by norm_num [mem_Ici]) (by norm_num [mem_Ici])
      (by norm_num),
    sensitiveExposure_le_resistantGain admissible dose h₀ hx (by norm_num) (by norm_num), ?_⟩
  obtain ⟨L, hlim, hbound⟩ := exists_limit_sensitiveExposure admissible dose h₀ hx
  exact ⟨L, hlim, by norm_num at hbound; exact hbound⟩

example : IsSolution P (fun _ => 1) 0 0 (fun _ => 0) (fun _ => 0) := isSolution_zero _ _

private theorem measured : constantDoseObservations P (1 / 2) =
    ![1 / 2, 1 / 4, 0, -1 / 64, 3 / 64, 31 / 64] := by
  funext i
  fin_cases i <;> norm_num [constantDoseObservations, observations_eq admissible (s := 1 / 2)
    (by norm_num), Matrix.cons_val, Fin.castLE]

example {q : Params} (hq : q.Admissible) {s : ℝ} (hs : s ∈ Ioo 0 1)
    (hy : constantDoseObservations q s = ![1 / 2, 1 / 4, 0, -1 / 64, 3 / 64, 31 / 64]) :
    q = P ∧ s = 1 / 2 := by
  obtain ⟨hpq, hst⟩ := identifiable_from_constant_doses admissible hq (by norm_num)
    (by norm_num) (by norm_num) hs (measured.trans hy.symm)
  exact ⟨hpq.symm, hst.symm⟩

-- Without cytotoxicity the six observations can agree for distinct admissible parameter sets.
example : ∃ p q : Params, p.Admissible ∧ q.Admissible ∧ p ≠ q ∧
    constantDoseObservations p (1 / 2) = constantDoseObservations q (1 / 2) := by
  let p : Params := ⟨1 / 8, 0, 0, 1 / 2⟩
  let q : Params := ⟨1 / 4, 0, 0, 3 / 4⟩
  have hp : p.Admissible := by norm_num [p, Params.Admissible]
  have hq : q.Admissible := by norm_num [q, Params.Admissible]
  refine ⟨p, q, hp, hq, fun h => ?_, ?_⟩
  · have := congrArg Params.ε h
    norm_num [p, q] at this
  · funext i
    fin_cases i <;> norm_num [constantDoseObservations,
      observations_eq hp (s := 1 / 2) (by norm_num), observations_eq hq (s := 1 / 2) (by norm_num),
      Matrix.cons_val, Fin.castLE, p, q]

end DomainsTest.Biology.Bioinformatics.DrugInducedResistanceModel
