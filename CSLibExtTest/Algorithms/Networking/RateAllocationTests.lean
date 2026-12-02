/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Algorithms.Networking.RateAllocation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # Tests for finite rate networks -/

namespace Cslib.Algorithms.Networking

private def shared : RateNetwork 1 2 where
  capacity := fun _ => 2
  routing := fun _ _ => 1
  capacity_pos := fun _ => by norm_num
  routing_nonneg := fun _ _ => by norm_num

-- Compute all three constraining halfspaces for the shared link.
private theorem mem_shared (x : Fin 2 → ℝ) :
    x ∈ shared.feasible ↔ 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 0 + x 1 ≤ 2 := by
  simp [RateNetwork.mem_feasible_iff, shared, Fin.forall_fin_two, Fin.sum_univ_two, and_assoc]

example : shared.IsBinary := shared.isBinary_iff.2 fun _ _ => Or.inr rfl

example : ![1, 1] ∈ shared.feasible := by
  norm_num [mem_shared]

example : shared.Saturated ![1, 1] 0 := by
  norm_num [RateNetwork.saturated_iff, shared, Fin.sum_univ_two]

example : ![0, 1] ∈ shared.feasible ∧ ¬ shared.Saturated ![0, 1] 0 := by
  constructor
  · norm_num [mem_shared]
  · norm_num [RateNetwork.saturated_iff, shared, Fin.sum_univ_two]

example : ![1, 2] ∉ shared.feasible ∧ ![-1, 1] ∉ shared.feasible := by
  norm_num [mem_shared]

-- Compute a convex combination of two distinct feasible boundary points directly.
example : ![2, 0] ∈ shared.feasible ∧ ![0, 2] ∈ shared.feasible ∧
    (1 / 4 : ℝ) • (![2, 0] : Fin 2 → ℝ) + (3 / 4 : ℝ) • ![0, 2] ∈ shared.feasible := by
  norm_num [mem_shared, Pi.smul_apply, Pi.add_apply, smul_eq_mul]

-- An explicit coordinate box witnesses boundedness in this instance.
example : shared.feasible ⊆ Set.Icc (0 : Fin 2 → ℝ) (fun _ => 2) := by
  intro x hx
  obtain ⟨h₀, h₁, hsum⟩ := (mem_shared x).1 hx
  have h₀' : x 0 ≤ 2 := (le_add_of_nonneg_right h₁).trans hsum
  have h₁' : x 1 ≤ 2 := (le_add_of_nonneg_left h₀).trans hsum
  exact ⟨fun i => by fin_cases i <;> assumption, fun i => by fin_cases i <;> assumption⟩

-- Both sources use the shared link, so the public criterion gives boundedness.
example : Bornology.IsBounded shared.feasible := by
  apply shared.isBounded_feasible_iff.mpr
  intro s
  exact ⟨0, by norm_num [RateNetwork.mem_route_iff, shared]⟩

private noncomputable def fractional : RateNetwork 1 2 where
  capacity := fun _ => 2
  routing := Matrix.of fun _ => ![1 / 2, 0]
  capacity_pos := fun _ => by norm_num
  routing_nonneg := by
    intro l s
    fin_cases s <;> norm_num

example : 0 ∈ fractional.route 0 ∧ fractional.route 1 = ∅ := by
  constructor
  · norm_num [RateNetwork.mem_route_iff, fractional]
  · ext l
    simp [RateNetwork.mem_route_iff, fractional]

example : ¬ fractional.IsBinary := by
  intro h
  have h₀ := fractional.isBinary_iff.1 h 0 0
  norm_num [fractional] at h₀

-- A rate of four contributes two units of load; the unused coordinate is unconstrained above.
example (r : ℝ) (hr : 0 ≤ r) : ![4, r] ∈ fractional.feasible ∧ fractional.Saturated ![4, r] 0 := by
  norm_num [RateNetwork.mem_feasible_iff, RateNetwork.saturated_iff, fractional,
    Fin.forall_fin_two, Fin.sum_univ_two, hr]

-- Boundedness would force source 1 to use a link, but its routing coefficient is zero.
example : ¬ Bornology.IsBounded fractional.feasible := by
  intro hb
  obtain ⟨l, hl⟩ := fractional.isBounded_feasible_iff.mp hb 1
  norm_num [RateNetwork.mem_route_iff, fractional] at hl

-- A routing coefficient above one is allowed and multiplies the load accordingly.
private def duplicated : RateNetwork 1 1 where
  capacity := fun _ => 2
  routing := fun _ _ => 2
  capacity_pos := fun _ => by norm_num
  routing_nonneg := fun _ _ => by norm_num

example : duplicated.Saturated ![1] 0 ∧ ![2] ∉ duplicated.feasible := by
  norm_num [RateNetwork.saturated_iff, RateNetwork.mem_feasible_iff, duplicated]

private def noLinks : RateNetwork 0 1 where
  capacity := fun l => l.elim0
  routing := fun l => l.elim0
  capacity_pos := fun l => l.elim0
  routing_nonneg := fun l => l.elim0

example (r : ℝ) : ![r] ∈ noLinks.feasible ↔ 0 ≤ r := by
  simp [RateNetwork.mem_feasible_iff]

example : ∃ r : ℝ, 0 < r ∧ (fun _ => r) ∈ noLinks.feasible :=
  noLinks.exists_pos_const_mem_feasible

private def noSources : RateNetwork 1 0 where
  capacity := fun _ => 2
  routing := fun _ s => s.elim0
  capacity_pos := fun _ => by norm_num
  routing_nonneg := fun _ s => s.elim0

example (x : Fin 0 → ℝ) : x ∈ noSources.feasible ∧ ¬ noSources.Saturated x 0 := by
  norm_num [RateNetwork.mem_feasible_iff, RateNetwork.saturated_iff, noSources]

-- Client: the network's public coordinate bound uses the fractional coefficient, not just capacity.
example {x : Fin 2 → ℝ} (hx : x ∈ fractional.feasible) : x 0 ≤ 4 := by
  have h := fractional.rate_le_div_of_mem_route hx (s := 0) (l := 0) (by
    norm_num [RateNetwork.mem_route_iff, fractional])
  norm_num [fractional] at h
  exact h

end Cslib.Algorithms.Networking
