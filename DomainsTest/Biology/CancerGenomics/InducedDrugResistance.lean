/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.InducedDrugResistance
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Tests for the sensitive-resistant model with drug-induced resistance

Concrete positive and negative checks of every definition of
`Domains.Biology.CancerGenomics.InducedDrugResistance`, and uses of its theorems on the sample
parameters `ε = 1/3`, `α = 2/5`, `d = 3/7`, `p_r = 1/2` with the dose `u ≡ 1`.
-/

@[expose] public section

namespace DomainsTest.Biology.CancerGenomics.InducedDrugResistance

open Domains.Biology.CancerGenomics.InducedDrugResistance Set Filter Topology

local notation "pEx" => (⟨1 / 3, 2 / 5, 3 / 7, 1 / 2⟩ : Params)

local notation "qEx" => (⟨1 / 3, 1 / 5, 3 / 7, 1 / 2⟩ : Params)

theorem pEx_admissible : Params.Admissible pEx := by
  norm_num [Params.Admissible]

theorem qEx_admissible : Params.Admissible qEx := by
  norm_num [Params.Admissible]

/-! ### Parameters and vector field -/

example : ¬ (⟨0, 1, 1, 1⟩ : Params).Admissible := by
  norm_num [Params.Admissible]

example : ¬ (⟨1, 1, 1, 0⟩ : Params).Admissible := by
  norm_num [Params.Admissible]

example : fieldS ⟨1, 1, 1, 1⟩ 1 (1 / 2) (1 / 4) = -11 / 8 := by
  norm_num [fieldS]

example (p : Params) (u R : ℝ) : fieldS p u 0 R = 0 := by
  simp [fieldS]

example : fieldS pEx 0 (1 / 2) 0 ≠ 0 := by
  norm_num [fieldS]

example : fieldR ⟨1, 1, 1, 1⟩ 1 (1 / 2) (1 / 4) = 17 / 16 := by
  norm_num [fieldR]

example (p : Params) (u : ℝ) : fieldR p u 0 1 = 0 := by
  simp [fieldR]

example : fieldR pEx 0 (1 / 2) 0 ≠ 0 := by
  norm_num [fieldR]

/-! ### Triangle and doses -/

example : ((1 / 2 : ℝ), (1 / 2 : ℝ)) ∈ triangle := by
  norm_num [triangle]

example : ((1 : ℝ), (1 : ℝ)) ∉ triangle := by
  norm_num [triangle]

example : ((-1 : ℝ), (0 : ℝ)) ∉ triangle := by
  norm_num [triangle]

theorem dose_one : IsDose 1 (fun _ => 1) :=
  ⟨measurable_const, fun _ _ => ⟨zero_le_one, le_rfl⟩⟩

example : ¬ IsDose 1 (fun t => t) := fun h => by
  have := (h.2 2 (by norm_num)).2
  norm_num at this

example : ¬ IsDose 1 (fun _ => -1) := fun h => by
  have := (h.2 0 le_rfl).1
  norm_num at this

/-! ### Solutions -/

example : IsSolution pEx (fun _ => 1) 0 0 (fun _ => 0) (fun _ => 0) :=
  isSolution_zero _ _

example : IsSolution pEx (fun _ => 1) 0 1 (fun _ => 0) (fun _ => 1) :=
  isSolution_resistant _ _

example : ¬ IsSolution ⟨1, 0, 0, 1⟩ (fun _ => 0) 1 0 (fun _ => 1) (fun _ => 0) := by
  intro h
  have := (h.2.2 1 zero_le_one).2
  norm_num [fieldR] at this

example : ∃ S R : ℝ → ℝ, IsSolution pEx (fun _ => 1) (1 / 2) 0 S R :=
  (exists_unique_solution pEx_admissible dose_one (by norm_num [triangle])).1

example {S R : ℝ → ℝ} (h : IsSolution pEx (fun _ => 1) (1 / 2) 0 S R) :
    (S 3, R 3) ∈ triangle :=
  (exists_unique_solution pEx_admissible dose_one (by norm_num [triangle])).2.2 S R h 3
    (by norm_num)

example {S R : ℝ → ℝ} (h : IsSolution pEx (fun _ => 1) (1 / 2) 0 S R) :
    Tendsto (fun t => (S t, R t)) atTop (𝓝 (0, 1)) :=
  tendsto_resistant pEx_admissible dose_one (by norm_num [triangle]) (by norm_num) h

/-! ### Chosen solution and volume derivatives -/

theorem solutionPair_zero (t : ℝ) (ht : 0 ≤ t) :
    (solutionPair pEx (fun _ => 1) 0 0).1 t = 0 :=
  ((exists_unique_solution pEx_admissible dose_one (by norm_num [triangle])).2.1 _ _ _ _
    (isSolution_solutionPair (isSolution_zero _ _)) (isSolution_zero _ _) t ht).1

example : (solutionPair pEx (fun _ => 1) 0 0).1 1 ≠ 1 := by
  rw [solutionPair_zero 1 zero_le_one]
  norm_num

theorem observations_pEx : observations pEx (1 / 4) =
    ![1 / 4, 3 / 16, 9 / 112, 1 / 16, 61 / 3920, 573 / 3920, -37 / 768, -6143 / 26880] := by
  rw [observations_eq pEx_admissible (by norm_num)]
  ext i
  fin_cases i <;> norm_num

example : volumeDeriv pEx (fun _ => 0) (1 / 4) 0 0 = 1 / 4 := by
  have := congrFun observations_pEx 0
  simpa [observations] using this

example : volumeDeriv pEx (fun _ => 0) (1 / 4) 0 1 ≠ 0 := by
  have := congrFun observations_pEx 1
  simp only [observations, Matrix.cons_val] at this
  rw [this]
  norm_num

example : volumeDeriv pEx (fun t => t) (1 / 4) 0 3 = -6143 / 26880 := by
  have := congrFun observations_pEx 7
  simpa [observations] using this

theorem observations_qEx_four : observations qEx (1 / 4) 4 ≠ 61 / 3920 := by
  rw [observations_eq qEx_admissible (by norm_num)]
  norm_num

example : observations pEx (1 / 4) ≠ observations qEx (1 / 4) := fun h => by
  have h4 := congrFun h 4
  rw [observations_pEx] at h4
  exact observations_qEx_four (by rw [← h4]; norm_num)

/-! ### Identifiability -/

example {q : Params} (hq : q.Admissible) {S₀ : ℝ} (hS₀ : S₀ ∈ Ioo 0 1)
    (h : observations pEx (1 / 4) = observations q S₀) : q.α = 2 / 5 := by
  have := (identifiable pEx_admissible hq (by norm_num) (by norm_num) hS₀ h).1
  rw [← this]

example : ¬ ∀ q : Params, q.Admissible → observations pEx (1 / 4) = observations q (1 / 4) :=
  fun h => by
    have := (identifiable pEx_admissible qEx_admissible (by norm_num) (by norm_num) (by norm_num)
      (h qEx qEx_admissible)).1
    have h2 := congrArg Params.α this
    norm_num at h2

example : ∀ u : ℝ → ℝ, IsSolution pEx u 0 0 (fun _ => 0) (fun _ => 0) :=
  (sensitiveResistant_main pEx_admissible).2.2.1

end DomainsTest.Biology.CancerGenomics.InducedDrugResistance
