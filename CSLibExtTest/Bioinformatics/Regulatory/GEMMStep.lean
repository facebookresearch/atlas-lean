/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.Regulatory.GEMMStep
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# GEM M-step tests

Three candidate events with effective read counts `N = (5, 1, 3)` and sparseness `αs = 2`. Without
a motif the middle event, with one read, is eliminated, as in GPS. A motif pseudo-count
`α = (0, 3/2, 0)` rescues it: the update is `(2/3, 1/9, 2/9)`. A pseudo-count `α = (0, 1, 0)` puts
it on the boundary `N m = αs - α m`, where it is still eliminated. The update beats the uniform
vector on the truncated objective, and the vector `(0, 0, 1)`, which `Real.log 0 = 0` gives the
junk value `0`, shows why `mStep_add_spec` only compares vectors that are positive on the surviving
events.
-/

namespace Cslib.Bioinformatics.Regulatory.GEM

open Real Cslib.Bioinformatics.Regulatory.GPS

/-- Effective read counts of three candidate events. -/
noncomputable def N₃ : Fin 3 → ℝ := ![5, 1, 3]

/-- Motif pseudo-counts that rescue the middle event. -/
noncomputable def αRescue : Fin 3 → ℝ := ![0, 3 / 2, 0]

/-- Motif pseudo-counts that put the middle event on the elimination boundary. -/
noncomputable def αEdge : Fin 3 → ℝ := ![0, 1, 0]

example : mStep 2 (N₃ + αRescue) = ![2 / 3, 1 / 9, 2 / 9] := by
  funext j
  fin_cases j <;> norm_num [mStep, survivorWeight, N₃, αRescue, Fin.sum_univ_three]

/-- Without a motif the middle event, with one read, is eliminated. -/
example : mStep 2 (N₃ + 0) 1 = 0 :=
  ((mStep_add_spec (αs := 2) ⟨0, by norm_num [N₃]⟩).2.2 1).2 (by norm_num [N₃])

/-- With motif support the middle event survives. -/
example : mStep 2 (N₃ + αRescue) 1 ≠ 0 := by
  rw [Ne, ((mStep_add_spec (αs := 2) ⟨0, by norm_num [N₃, αRescue]⟩).2.2 1)]
  norm_num [N₃, αRescue]

/-- Boundary: an event with exactly `αs - α m` effective reads is eliminated. -/
example : mStep 2 (N₃ + αEdge) 1 = 0 :=
  ((mStep_add_spec (αs := 2) ⟨0, by norm_num [N₃, αEdge]⟩).2.2 1).2 (by norm_num [N₃, αEdge])

/-- The update sums to one. -/
example : ∑ m, mStep 2 (N₃ + αRescue) m = 1 :=
  (mStep_add_spec (αs := 2) ⟨0, by norm_num [N₃, αRescue]⟩).1.2

/-- The update beats the uniform vector on the truncated objective. -/
example : truncatedQ 2 (N₃ + αRescue) (fun _ => 1 / 3) <
    truncatedQ 2 (N₃ + αRescue) (mStep 2 (N₃ + αRescue)) := by
  refine (mStep_add_spec (αs := 2) ⟨0, by norm_num [N₃, αRescue]⟩).2.1 _ (fun _ => by norm_num)
    (by norm_num [Fin.sum_univ_three]) (fun _ _ => by norm_num) fun h => ?_
  have := congrFun h 0
  norm_num [mStep, survivorWeight, N₃, αRescue, Fin.sum_univ_three] at this

/-- Junk value: `(0, 0, 1)` vanishes on surviving events, and `Real.log 0 = 0` gives it the
truncated objective `0`, above the value at the update. -/
example : truncatedQ 2 (N₃ + αRescue) (mStep 2 (N₃ + αRescue)) <
    truncatedQ 2 (N₃ + αRescue) ![0, 0, 1] := by
  have hupd : mStep 2 (N₃ + αRescue) = ![2 / 3, 1 / 9, 2 / 9] := by
    funext j
    fin_cases j <;> norm_num [mStep, survivorWeight, N₃, αRescue, Fin.sum_univ_three]
  rw [hupd]
  have h1 : log (2 / 3 : ℝ) < 0 := log_neg (by norm_num) (by norm_num)
  have h2 : log (1 / 9 : ℝ) < 0 := log_neg (by norm_num) (by norm_num)
  have h3 : log (2 / 9 : ℝ) < 0 := log_neg (by norm_num) (by norm_num)
  norm_num [truncatedQ, survivorWeight, N₃, αRescue, Fin.sum_univ_three]
  linarith

end Cslib.Bioinformatics.Regulatory.GEM
