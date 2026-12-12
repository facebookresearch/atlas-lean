/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.TwoProcessorUnitNoWaitJobShopChainsCompletionTimeDefs
import Mathlib.Algebra.BigOperators.Fin

namespace MetaMathlibExt.Complexity.NPComplete.TwoProcessorUnitNoWaitJobShopChainsCompletionTime

open JobShopScheduling (JobShopSchedulingInstance taskLength taskProcessor)
open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- Two one-task jobs, a unit task on processor `1` and a unit task on processor `2`, bound `K`
on the total completion time,
and the arcs `arcs`. -/
private abbrev twoJobs (K : ℕ) (arcs : List (ℕ × ℕ)) :
    TwoProcessorUnitNoWaitJobShopChainsCompletionTimeInstance :=
  ((2, [[(1, 1)], [(1, 2)]], K), arcs)

/-- The decision problem accepts an encoding exactly when the instance is well formed and
feasible. -/
example (i : TwoProcessorUnitNoWaitJobShopChainsCompletionTimeInstance) :
    twoProcessorUnitNoWaitJobShopChainsCompletionTimeDec (bitEncode i) = true ↔
      WellFormed i ∧ TwoProcessorUnitNoWaitJobShopChainsCompletionTimeFeasible i := by
  simp [twoProcessorUnitNoWaitJobShopChainsCompletionTimeDec, bitDecode_bitEncode]

/-- The single arc `0 → 1` is a chain: it has no cycle. -/
private theorem twoJobs_wellFormed (K : ℕ) (hK : 0 < K) : WellFormed (twoJobs K [(0, 1)]) := by
  refine ⟨by
      unfold JobShopScheduling.WellFormed; dsimp only
      exact ⟨by decide, by decide, by decide, by decide, hK⟩,
    rfl, by dsimp only; decide, by dsimp only; decide, by dsimp only; decide,
    by dsimp only; decide, ?_⟩
  have harc : ∀ a b, Arc (twoJobs K [(0, 1)]) a b →
      (a : ℕ) = 0 ∧ (b : ℕ) = 1 := by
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

/-- The arc `0 → 1` makes job `1` start after job `0` completes: completion times `1 + 2 = 3`. -/
private theorem chain_feasible :
    TwoProcessorUnitNoWaitJobShopChainsCompletionTimeFeasible (twoJobs 3 [(0, 1)]) :=
  ⟨fun t => t.1.1, by decide, by decide, by decide, by unfold Arc; decide,
    fun j => j.1 + 1, by decide, by decide⟩

/-- The arc forces job `1` to complete at time `2` or later: total completion time
at least `1 + 2 = 3`. -/
private theorem chain_infeasible :
    ¬ TwoProcessorUnitNoWaitJobShopChainsCompletionTimeFeasible (twoJobs 2 [(0, 1)]) := by
  rintro ⟨σ, -, -, -, harc, C, hC, hsum⟩
  have a := harc ⟨0, by decide⟩ ⟨1, by decide⟩ (by unfold Arc; decide)
    ⟨0, by decide⟩ ⟨0, by decide⟩ rfl rfl
  have c0 := hC ⟨0, by decide⟩ ⟨0, by decide⟩ rfl
  have c1 := hC ⟨1, by decide⟩ ⟨0, by decide⟩ rfl
  change ∑ j : Fin 2, C j ≤ 2 at hsum
  rw [Fin.sum_univ_two] at hsum
  change σ _ + 1 ≤ σ _ at a
  change C 0 = σ _ + 1 at c0
  change C 1 = σ _ + 1 at c1
  omega

/-- Without the arc both jobs run at time `0` on their own processors. -/
example : TwoProcessorUnitNoWaitJobShopChainsCompletionTimeFeasible (twoJobs 2 []) :=
  ⟨fun _ => 0, by decide, by decide, by decide, by unfold Arc; decide, fun _ => 1,
    by decide, by decide⟩

/-- The decision problem accepts the encoding of the chain instance with bound `3`. -/
example :
    twoProcessorUnitNoWaitJobShopChainsCompletionTimeDec (bitEncode (twoJobs 3 [(0, 1)])) =
      true := by
  simp [twoProcessorUnitNoWaitJobShopChainsCompletionTimeDec, bitDecode_bitEncode,
    twoJobs_wellFormed 3 (by decide), chain_feasible]

/-- It rejects the encoding of the well-formed chain instance with bound `2`. -/
example : WellFormed (twoJobs 2 [(0, 1)]) ∧
    twoProcessorUnitNoWaitJobShopChainsCompletionTimeDec (bitEncode (twoJobs 2 [(0, 1)])) = false :=
  ⟨twoJobs_wellFormed 2 (by decide), by
    simp [twoProcessorUnitNoWaitJobShopChainsCompletionTimeDec, bitDecode_bitEncode,
      chain_infeasible]⟩

/-- Malformed: the arcs `0 → 1` and `1 → 0` form a cycle. -/
example : ¬ WellFormed (twoJobs 3 [(0, 1), (1, 0)]) := by
  rintro ⟨-, -, -, -, -, -, hc⟩
  exact hc ⟨0, by decide⟩
    (.tail (b := (⟨1, by decide⟩ : Fin 2))
      (.single (by unfold Arc; decide))
      (by unfold Arc; decide))

/-- Malformed: an arc must name two jobs. -/
example : ¬ WellFormed (twoJobs 3 [(0, 2)]) := by
  rintro ⟨-, -, -, h, -⟩
  exact absurd (h (0, 2) (by decide)) (by decide)

/-- Malformed: two arcs may not share their tail. -/
example : ¬ WellFormed (((2, [[(1, 1)], [(1, 2)], [(1, 1)]], 9), [(0, 1), (0, 2)]) :
    TwoProcessorUnitNoWaitJobShopChainsCompletionTimeInstance) := by
  rintro ⟨-, -, -, -, h, -⟩
  exact absurd (h (0, 1) (by decide) (0, 2) (by decide) rfl) (by decide)

/-- Malformed: tasks must have unit length. -/
example : ¬ WellFormed (((2, [[(2, 1)]], 9), []) :
    TwoProcessorUnitNoWaitJobShopChainsCompletionTimeInstance) := by
  rintro ⟨-, -, h, -⟩
  exact absurd (h [(2, 1)] (by decide) (2, 1) (by decide)) (by decide)

/-- Malformed: three processors. -/
example : ¬ WellFormed (((3, [[(1, 3)]], 9), []) :
    TwoProcessorUnitNoWaitJobShopChainsCompletionTimeInstance) := by
  rintro ⟨-, h, -⟩
  exact absurd h (by decide)

/-- A lone continuation bit is a truncated instance encoding. -/
example : twoProcessorUnitNoWaitJobShopChainsCompletionTimeDec [true] = false := by
  have h : bitDecode (α := TwoProcessorUnitNoWaitJobShopChainsCompletionTimeInstance) [true] =
    none := rfl
  simp [twoProcessorUnitNoWaitJobShopChainsCompletionTimeDec, h]

end MetaMathlibExt.Complexity.NPComplete.TwoProcessorUnitNoWaitJobShopChainsCompletionTime
