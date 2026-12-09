/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.FairDivision.ThreeAgentEFX
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for complete EFX allocations for three additive agents

* The theorem applies to every additive instance, here three agents valuing four goods at
  `i + g + 1`.
* For one positive additive valuation, every partition can be replaced by one whose bundles are
  all EFX-feasible: here two goods of values `1` and `3`, first placed in one bundle of two.
* Giving each of three agents one of three goods is EFX, while giving agent `0` nothing and
  agent `1` two goods of positive value is not.
-/

open Finset MathlibExt.GameTheory.FairDivision
open MathlibExt.GameTheory.FairDivision.PartialEFXAllocation
open MathlibExt.GameTheory.FairDivision.ThreeAgentEFX
open scoped NNReal

namespace MathlibExtTest.GameTheory.FairDivision.ThreeAgentEFX

-- Agent `i` values good `g` at `i + g + 1`.
private noncomputable def w : Fin 3 → Fin 4 → ℝ≥0 := fun i g => ((i : ℕ) + (g : ℕ) + 1 : ℕ)

private noncomputable def v₃ : ValuationProfile (Fin 3) (Fin 4) :=
  ⟨fun i S => ∑ g ∈ S, w i g, fun _ _ _ h => sum_le_sum_of_subset h, fun _ => sum_empty⟩

-- The theorem gives a complete EFX allocation of the four goods.
example : ∃ X : PartialAllocation (Fin 3) (Fin 4), IsComplete X ∧ (partialEFXPredicate v₃ X).val :=
  exists_isComplete_partialEFXPredicate v₃ fun i S => by
    change ∑ g ∈ S, w i g = ∑ g ∈ S, ∑ x ∈ ({g} : Finset (Fin 4)), w i x
    simp

-- Two goods of values `1` and `3`, first in one bundle, are split into EFX-feasible bundles.
example : ∃ Y : Fin 2 → Finset (Fin 2), IsPartitionOf Y univ ∧
    (∀ k, Feasible (![1, 3] : Fin 2 → ℝ) Y k) ∧ ∀ b, (0 : ℝ) ≤ worth ![1, 3] (Y b) :=
  exists_feasible_partition (fun g => by fin_cases g <;> norm_num)
    (isPartitionOf_pair (disjoint_empty_right _) (union_empty _))
    (fun _ => sum_nonneg fun g _ => by fin_cases g <;> norm_num)

-- Giving each of three agents one of three goods is EFX.
example : IsEFXAllocation (fun _ _ => (1 : ℝ)) (fun i : Fin 3 => ({i} : Finset (Fin 3))) := by
  refine ⟨⟨fun a b hab => disjoint_singleton.2 hab, by ext x; simp⟩, fun i l _ h hh => ?_⟩
  rw [mem_singleton] at hh
  subst hh
  simp [worth]

-- Agent `0`, holding nothing, strongly envies agent `1`, holding two goods of positive value.
example : ¬ Feasible (fun _ : Fin 3 => (1 : ℝ)) (tri ∅ {0, 1} {2}) 0 := fun h => by
  have := h 1 (by decide) 0 (by simp [tri])
  norm_num [worth, tri] at this

end MathlibExtTest.GameTheory.FairDivision.ThreeAgentEFX
