/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.UnitMultiprocessorTaskJobShopChainsCompletionTimeDefs
import Mathlib.Algebra.BigOperators.Fin

namespace MetaMathlibExt.Complexity.NPComplete.UnitMultiprocessorTaskJobShopChainsCompletionTime

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open UnitMultiPurposeJobShopMakespan (UnitMultiPurposeJobShopInstance Operation eligible
  IsMPMInstance)
open UnitMultiprocessorTaskJobShopMakespan (IsUnitMPTSchedule)

/-- Two one-task jobs on different processors, job `0` on `{1}` and job `1` on `{2}`, total
completion time bound `K`, and the arcs `arcs`. -/
private abbrev twoJobs (K : ℕ) (arcs : List (ℕ × ℕ)) :
    UnitMultiprocessorTaskJobShopChainsCompletionTimeInstance :=
  ((2, [[[1]], [[2]]], K), arcs)

example (i : UnitMultiprocessorTaskJobShopChainsCompletionTimeInstance) :
    unitMultiprocessorTaskJobShopChainsCompletionTimeDec (bitEncode i) = true ↔
      WellFormed i ∧ UnitMultiprocessorTaskJobShopChainsCompletionTimeFeasible i := by
  simp [unitMultiprocessorTaskJobShopChainsCompletionTimeDec, bitDecode_bitEncode]

/-- The single arc `0 → 1` is a chain: it has no cycle. -/
private theorem twoJobs_wellFormed (K : ℕ) : WellFormed (twoJobs K [(0, 1)]) := by
  refine ⟨by
      unfold UnitMultiprocessorTaskJobShopMakespan.WellFormed IsMPMInstance; dsimp only; decide,
    by dsimp only; decide, by dsimp only; decide, by dsimp only; decide, ?_⟩
  have harc : ∀ a b, Arc (twoJobs K [(0, 1)]) a b → (a : ℕ) = 0 ∧ (b : ℕ) = 1 := by
    unfold Arc; dsimp only; decide
  have htrans : ∀ a b, Relation.TransGen (Arc (twoJobs K [(0, 1)])) a b →
      (a : ℕ) = 0 ∧ (b : ℕ) = 1 := by
    intro a b h
    induction h with
    | single h => exact harc _ _ h
    | tail _ h ih => exact ⟨ih.1, (harc _ _ h).2⟩
  intro j h
  have := htrans j j h
  omega

/-- The arcs `0 → 1` and `1 → 0` form a cycle. -/
example : ¬ WellFormed (twoJobs 3 [(0, 1), (1, 0)]) := by
  rintro ⟨-, -, -, -, hc⟩
  exact hc ⟨0, by decide⟩
    (.tail (b := (⟨1, by decide⟩ : Fin 2)) (.single (by unfold Arc; decide))
      (by unfold Arc; decide))

/-- An arc must name two jobs. -/
example : ¬ WellFormed (twoJobs 3 [(0, 2)]) := by
  rintro ⟨-, h, -⟩
  exact absurd (h (0, 2) (by decide)) (by decide)

/-- Two arcs may not share their tail. -/
example : ¬ WellFormed (((2, [[[1]], [[2]], [[1]]], 9), [(0, 1), (0, 2)]) :
    UnitMultiprocessorTaskJobShopChainsCompletionTimeInstance) := by
  rintro ⟨-, -, h, -⟩
  exact absurd (h (0, 1) (by decide) (0, 2) (by decide) rfl) (by decide)

/-- With the arc `0 → 1`, job `1` starts after job `0` completes: completion times `1` and `2`
sum to `3`. -/
private theorem chain_three_feasible :
    UnitMultiprocessorTaskJobShopChainsCompletionTimeFeasible (twoJobs 3 [(0, 1)]) := by
  have h : ∀ t t' : Operation (twoJobs 3 [(0, 1)]).1, t ≠ t' → (t.1 : ℕ) ≠ t'.1 := by decide
  exact ⟨fun t => t.1, ⟨fun t t' hne _ => h t t' hne, by decide⟩,
    by unfold Arc; decide, fun j => j.1 + 1, by decide, by decide⟩

/-- The arc forces a total completion time of at least `1 + 2 = 3`. -/
private theorem chain_two_infeasible :
    ¬ UnitMultiprocessorTaskJobShopChainsCompletionTimeFeasible (twoJobs 2 [(0, 1)]) := by
  rintro ⟨σ, -, harc, C, hC, hsum⟩
  have a := harc ⟨0, by decide⟩ ⟨1, by decide⟩ (by unfold Arc; decide) ⟨0, by decide⟩
    ⟨0, by decide⟩ rfl rfl
  have c0 := hC ⟨0, by decide⟩ ⟨0, by decide⟩ rfl
  have c1 := hC ⟨1, by decide⟩ ⟨0, by decide⟩ rfl
  change ∑ j : Fin 2, C j ≤ 2 at hsum
  rw [Fin.sum_univ_two] at hsum
  change C 0 = σ _ + 1 at c0
  change C 1 = σ _ + 1 at c1
  omega

/-- Without the arc both jobs may complete at time `1`. -/
example : UnitMultiprocessorTaskJobShopChainsCompletionTimeFeasible (twoJobs 2 []) := by
  have h : ∀ t t' : Operation (twoJobs 2 []).1, t ≠ t' → ∀ M ∈ eligible _ t,
      M ∉ eligible _ t' := by
    unfold eligible; decide
  exact ⟨fun _ => 0, ⟨fun t t' hne ⟨M, h1, h2⟩ => absurd h2 (h t t' hne M h1), by decide⟩,
    by unfold Arc; decide, fun _ => 1, by decide, by decide⟩

/-- The decision problem accepts the encoding of the chain instance with bound `3`. -/
example :
    unitMultiprocessorTaskJobShopChainsCompletionTimeDec (bitEncode (twoJobs 3 [(0, 1)])) =
      true := by
  simp [unitMultiprocessorTaskJobShopChainsCompletionTimeDec, bitDecode_bitEncode,
    twoJobs_wellFormed, chain_three_feasible]

/-- It rejects the encoding of the well-formed chain instance with bound `2`. -/
example :
    unitMultiprocessorTaskJobShopChainsCompletionTimeDec (bitEncode (twoJobs 2 [(0, 1)])) =
      false := by
  simp [unitMultiprocessorTaskJobShopChainsCompletionTimeDec, bitDecode_bitEncode,
    chain_two_infeasible]

/-- A lone continuation bit is a truncated instance encoding. -/
example : unitMultiprocessorTaskJobShopChainsCompletionTimeDec [true] = false := by
  have h : bitDecode (α := UnitMultiprocessorTaskJobShopChainsCompletionTimeInstance) [true] =
    none := rfl
  simp [unitMultiprocessorTaskJobShopChainsCompletionTimeDec, h]

end MetaMathlibExt.Complexity.NPComplete.UnitMultiprocessorTaskJobShopChainsCompletionTime
