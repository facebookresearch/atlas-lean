/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.ThreeProcessorUnitNoWaitJobShopCompletionTimeDefs
import Mathlib.Algebra.BigOperators.Fin

namespace MetaMathlibExt.Complexity.NPComplete.ThreeProcessorUnitNoWaitJobShopCompletionTime

open JobShopScheduling (JobShopSchedulingInstance taskLength taskProcessor)
open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

example (i : JobShopSchedulingInstance) :
    threeProcessorUnitNoWaitJobShopCompletionTimeDec (bitEncode i) = true ↔
      WellFormed i ∧ ThreeProcessorUnitNoWaitJobShopCompletionTimeFeasible i := by
  simp [threeProcessorUnitNoWaitJobShopCompletionTimeDec, bitDecode_bitEncode]

/-- Start times given job by job, in the order of each job's tasks. -/
private def startsOf (s : List (List ℕ)) (i : JobShopSchedulingInstance)
    (t : JobShopScheduling.Task i) : ℕ :=
  (s.getD t.1 []).getD t.2 0

/-- Three one-task jobs of length `1`: two on processor `1`, one on processor `2`; bound `D`. -/
private abbrev three (D : ℕ) : JobShopSchedulingInstance := (3, [[(1, 1)], [(1, 1)], [(1, 2)]], D)

/-- `three K` is well-formed for positive `K`. -/
private theorem three_wellFormed {K : ℕ} (hK : 0 < K) : WellFormed (three K) := by
  refine ⟨⟨by dsimp only; decide, by dsimp only; decide, by dsimp only; decide,
    by dsimp only; decide, hK⟩, rfl, ?_⟩
  dsimp only
  decide

/-- Starting the jobs at `0`, `1` and `0` gives completion times `1 + 2 + 1 = 4`. -/
private theorem three_four_feasible :
    ThreeProcessorUnitNoWaitJobShopCompletionTimeFeasible (three 4) :=
  ⟨startsOf [[0], [1], [0]] _, by decide, by decide, by decide, fun j => [1, 2, 1].getD j 0,
    by decide, by decide⟩

/-- Total `3` forces every job to complete at `1`, so both processor-`1` jobs start at `0`. -/
private theorem three_three_infeasible :
    ¬ ThreeProcessorUnitNoWaitJobShopCompletionTimeFeasible (three 3) := by
  rintro ⟨σ, hinj, -, -, C, hC, hsum⟩
  have c0 := hC ⟨0, by decide⟩ ⟨0, by decide⟩ rfl
  have c1 := hC ⟨1, by decide⟩ ⟨0, by decide⟩ rfl
  have c2 := hC ⟨2, by decide⟩ ⟨0, by decide⟩ rfl
  change C ⟨0, by decide⟩ = σ ⟨⟨0, by decide⟩, ⟨0, by decide⟩⟩ + 1 at c0
  change C ⟨1, by decide⟩ = σ ⟨⟨1, by decide⟩, ⟨0, by decide⟩⟩ + 1 at c1
  change C ⟨2, by decide⟩ = σ ⟨⟨2, by decide⟩, ⟨0, by decide⟩⟩ + 1 at c2
  change ∑ j : Fin 3, C j ≤ 3 at hsum
  rw [Fin.sum_univ_three] at hsum
  change C ⟨0, by decide⟩ + C ⟨1, by decide⟩ + C ⟨2, by decide⟩ ≤ 3 at hsum
  exact absurd (hinj ⟨⟨0, by decide⟩, ⟨0, by decide⟩⟩ ⟨⟨1, by decide⟩, ⟨0, by decide⟩⟩ rfl
    (by omega)) (by decide)

/-- The decision problem accepts the encoding of `three 4`. -/
example : threeProcessorUnitNoWaitJobShopCompletionTimeDec (bitEncode (three 4)) = true := by
  simp [threeProcessorUnitNoWaitJobShopCompletionTimeDec, bitDecode_bitEncode,
    three_wellFormed, three_four_feasible]

/-- It rejects the encoding of the well-formed instance `three 3`. -/
example : WellFormed (three 3) ∧
    threeProcessorUnitNoWaitJobShopCompletionTimeDec (bitEncode (three 3)) = false := by
  refine ⟨three_wellFormed (by decide), ?_⟩
  simp [threeProcessorUnitNoWaitJobShopCompletionTimeDec, bitDecode_bitEncode,
    three_three_infeasible]

/-- Malformed: two processors. The completion-time predicate does not read `m`, so it accepts
the instance; `WellFormed` is what rejects it. -/
example : ThreeProcessorUnitNoWaitJobShopCompletionTimeFeasible
      (2, [[(1, 1)], [(1, 1)], [(1, 2)]], 4) ∧
    ¬ WellFormed (2, [[(1, 1)], [(1, 1)], [(1, 2)]], 4) ∧
    threeProcessorUnitNoWaitJobShopCompletionTimeDec
      (bitEncode ((2, [[(1, 1)], [(1, 1)], [(1, 2)]], 4) : JobShopSchedulingInstance)) =
        false := by
  have hw : ¬ WellFormed (2, [[(1, 1)], [(1, 1)], [(1, 2)]], 4) :=
    fun h => absurd h.2.1 (by decide)
  refine ⟨⟨startsOf [[0], [1], [0]] _, by decide, by decide, by decide,
    fun j => [1, 2, 1].getD j 0, by decide, by decide⟩, hw, ?_⟩
  simp [threeProcessorUnitNoWaitJobShopCompletionTimeDec, bitDecode_bitEncode, hw]

/-- Malformed: a task of length `2`, and bound `0`. -/
example : ¬ WellFormed (3, [[(2, 1)]], 4) ∧ ¬ WellFormed (three 0) := by
  refine ⟨fun h => by simpa using h.2.2, fun h => absurd h.1 ?_⟩
  unfold JobShopScheduling.WellFormed; decide

/-- A lone continuation bit is a truncated instance encoding. -/
example : threeProcessorUnitNoWaitJobShopCompletionTimeDec [true] = false := by
  have h : bitDecode (α := JobShopSchedulingInstance) [true] = none := rfl
  simp [threeProcessorUnitNoWaitJobShopCompletionTimeDec, h]

end MetaMathlibExt.Complexity.NPComplete.ThreeProcessorUnitNoWaitJobShopCompletionTime
