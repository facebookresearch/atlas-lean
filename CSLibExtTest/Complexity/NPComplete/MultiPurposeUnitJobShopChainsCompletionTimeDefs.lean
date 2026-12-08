/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.MultiPurposeUnitJobShopChainsCompletionTimeDefs
import Mathlib.Algebra.BigOperators.Fin

namespace MetaMathlibExt.Complexity.NPComplete.MultiPurposeUnitJobShopChainsCompletionTime

open MultiPurposeJobShopThreeJobs (MPMJobShopInstance Operation opLength IsMPMJobShopSchedule
  MPMWellFormed)
open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- Two machines, two one-operation unit jobs eligible for both machines, total-completion bound
`K`, and the arcs `as`. -/
private abbrev twoJobs (K : ℕ) (as : List (ℕ × ℕ)) :
    MultiPurposeUnitJobShopChainsCompletionTimeInstance :=
  ((2, [[(1, [1, 2])], [(1, [1, 2])]], K), as)

/-- The decision problem accepts an encoding exactly when the instance is well formed and
feasible. -/
example (i : MultiPurposeUnitJobShopChainsCompletionTimeInstance) :
    multiPurposeUnitJobShopChainsCompletionTimeDec (bitEncode i) = true ↔
      WellFormed i ∧ MultiPurposeUnitJobShopChainsCompletionTimeFeasible i := by
  simp [multiPurposeUnitJobShopChainsCompletionTimeDec, bitDecode_bitEncode]

/-- The single arc `0 → 1` has no cycle. -/
private theorem chain_acyclic (K : ℕ) (j : Fin 2) :
    ¬ Relation.TransGen (Arc (twoJobs K [(0, 1)])) j j := by
  have harc : ∀ a b, Arc (twoJobs K [(0, 1)]) a b → (a : ℕ) = 0 ∧ (b : ℕ) = 1 := by
    intro a b h
    unfold Arc at h
    simp only [List.mem_singleton, Prod.mk.injEq] at h
    exact h
  have htrans : ∀ a b, Relation.TransGen (Arc (twoJobs K [(0, 1)])) a b →
      (a : ℕ) = 0 ∧ (b : ℕ) = 1 := by
    intro a b h
    induction h with
    | single h => exact harc _ _ h
    | tail _ h ih => exact ⟨ih.1, (harc _ _ h).2⟩
  intro h
  have := htrans j j h
  omega

/-- The single arc `0 → 1` is a well-formed chain. -/
private theorem chain_wellFormed (K : ℕ) (hK : K = 3 ∨ K = 2) :
    WellFormed (twoJobs K [(0, 1)]) := by
  rcases hK with rfl | rfl <;>
  · exact ⟨by unfold MPMWellFormed; decide, by decide, by decide, by decide, by decide,
      chain_acyclic _⟩

/-- Job `j` at time `j` on machine `1`: completions `1 + 2 = 3`. -/
private theorem chain_three_feasible :
    MultiPurposeUnitJobShopChainsCompletionTimeFeasible (twoJobs 3 [(0, 1)]) :=
  ⟨fun _ => 1, fun t => t.1.1, ⟨by decide, by decide, by decide⟩, by unfold Arc; decide,
    fun j => j.1 + 1, by decide, by decide⟩

/-- The arc makes job `1` start after job `0` completes, even on the other machine, so the
total completion is at least `1 + 2 = 3`. -/
private theorem chain_two_infeasible :
    ¬ MultiPurposeUnitJobShopChainsCompletionTimeFeasible (twoJobs 2 [(0, 1)]) := by
  rintro ⟨a, σ, -, harc, C, hC, hsum⟩
  have h := harc ⟨0, by decide⟩ ⟨1, by decide⟩ (by unfold Arc; decide) ⟨0, by decide⟩
    ⟨0, by decide⟩ rfl rfl
  have c0 := hC ⟨0, by decide⟩ ⟨0, by decide⟩ rfl
  have c1 := hC ⟨1, by decide⟩ ⟨0, by decide⟩ rfl
  change σ ⟨⟨0, _⟩, ⟨0, _⟩⟩ + 1 ≤ σ ⟨⟨1, _⟩, ⟨0, _⟩⟩ at h
  change C ⟨0, _⟩ = σ ⟨⟨0, _⟩, ⟨0, _⟩⟩ + 1 at c0
  change C ⟨1, _⟩ = σ ⟨⟨1, _⟩, ⟨0, _⟩⟩ + 1 at c1
  change ∑ j : Fin 2, C j ≤ 2 at hsum
  rw [Fin.sum_univ_two] at hsum
  change C ⟨0, _⟩ + C ⟨1, _⟩ ≤ 2 at hsum
  omega

/-- Without the arc the jobs run at once on the two machines, total `2`. -/
example : MultiPurposeUnitJobShopChainsCompletionTimeFeasible (twoJobs 2 []) :=
  ⟨fun t => t.1.1 + 1, fun _ => 0, ⟨by decide, by decide, by decide⟩, by unfold Arc; decide,
    fun _ => 1, by decide, by decide⟩

/-- The decision problem accepts the encoding of the chain with bound `3`. -/
example : multiPurposeUnitJobShopChainsCompletionTimeDec (bitEncode (twoJobs 3 [(0, 1)])) =
    true := by
  simp [multiPurposeUnitJobShopChainsCompletionTimeDec, bitDecode_bitEncode,
    chain_wellFormed 3 (.inl rfl), chain_three_feasible]

/-- It rejects the encoding of the well-formed chain with bound `2`. -/
example : WellFormed (twoJobs 2 [(0, 1)]) ∧
    multiPurposeUnitJobShopChainsCompletionTimeDec (bitEncode (twoJobs 2 [(0, 1)])) = false :=
  ⟨chain_wellFormed 2 (.inr rfl), by
    simp [multiPurposeUnitJobShopChainsCompletionTimeDec, bitDecode_bitEncode,
      chain_two_infeasible]⟩

/-- Malformed but feasible: an operation of length `2` has a schedule within bound `2`, and
the decision problem rejects the instance only through `WellFormed`. -/
example : MultiPurposeUnitJobShopChainsCompletionTimeFeasible (((2, [[(2, [1])]], 2), [])) ∧
    multiPurposeUnitJobShopChainsCompletionTimeDec (bitEncode
      (((2, [[(2, [1])]], 2), []) : MultiPurposeUnitJobShopChainsCompletionTimeInstance)) =
        false := by
  have hw : ¬ WellFormed
      (((2, [[(2, [1])]], 2), []) : MultiPurposeUnitJobShopChainsCompletionTimeInstance) :=
    fun h => absurd (h.2.1 [(2, [1])] (by decide) (2, [1]) (by decide)) (by decide)
  refine ⟨⟨fun _ => 1, fun _ => 0, ⟨by decide, by decide, by decide⟩, by unfold Arc; decide,
    fun _ => 2, by decide, by decide⟩, ?_⟩
  simp [multiPurposeUnitJobShopChainsCompletionTimeDec, bitDecode_bitEncode, hw]

/-- Malformed: two arcs leaving job `0`, two arcs entering job `2`, or the cycle `0 → 1 → 0`. -/
example : ¬ WellFormed (((2, [[(1, [1])], [(1, [1])], [(1, [1])]], 9), [(0, 1), (0, 2)]) :
      MultiPurposeUnitJobShopChainsCompletionTimeInstance) ∧
    ¬ WellFormed (((2, [[(1, [1])], [(1, [1])], [(1, [1])]], 9), [(0, 2), (1, 2)]) :
      MultiPurposeUnitJobShopChainsCompletionTimeInstance) ∧
    ¬ WellFormed (twoJobs 9 [(0, 1), (1, 0)]) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · exact absurd (h.2.2.2.1 (0, 1) (by decide) (0, 2) (by decide) rfl) (by decide)
  · exact absurd (h.2.2.2.2.1 (0, 2) (by decide) (1, 2) (by decide) rfl) (by decide)
  · exact h.2.2.2.2.2 ⟨0, by decide⟩ (.tail (b := (⟨1, by decide⟩ : Fin 2))
      (.single (by unfold Arc; decide)) (by unfold Arc; decide))

/-- A lone continuation bit is a truncated instance encoding. -/
example : multiPurposeUnitJobShopChainsCompletionTimeDec [true] = false := by
  have h : bitDecode (α := MultiPurposeUnitJobShopChainsCompletionTimeInstance) [true] = none :=
    rfl
  simp [multiPurposeUnitJobShopChainsCompletionTimeDec, h]

end MetaMathlibExt.Complexity.NPComplete.MultiPurposeUnitJobShopChainsCompletionTime
