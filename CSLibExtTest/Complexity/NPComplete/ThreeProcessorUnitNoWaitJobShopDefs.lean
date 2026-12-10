/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.ThreeProcessorUnitNoWaitJobShopDefs

namespace MetaMathlibExt.Complexity.NPComplete.ThreeProcessorUnitNoWaitJobShop

open JobShopScheduling (JobShopSchedulingInstance taskLength taskProcessor)
open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

example (i : JobShopSchedulingInstance) :
    threeProcessorUnitNoWaitJobShopDec (bitEncode i) = true ↔
      WellFormed i ∧ ThreeProcessorUnitNoWaitJobShopFeasible i := by
  simp [threeProcessorUnitNoWaitJobShopDec, bitDecode_bitEncode]

/-- Start times given job by job, in the order of each job's tasks. -/
private def startsOf (s : List (List ℕ)) (i : JobShopSchedulingInstance)
    (t : JobShopScheduling.Task i) : ℕ :=
  (s.getD t.1 []).getD t.2 0

/-- Three one-task jobs of length `1`: two on processor `1`, one on processor `2`; bound `D`. -/
private abbrev three (D : ℕ) : JobShopSchedulingInstance := (3, [[(1, 1)], [(1, 1)], [(1, 2)]], D)

/-- All tasks of `three D` have length `1`. -/
private theorem three_wellFormed {D : ℕ} (hD : 0 < D) : WellFormed (three D) := by
  refine ⟨⟨⟨by dsimp only; decide, by dsimp only; decide, by dsimp only; decide,
    by dsimp only; decide, hD⟩, rfl, 1, ?_⟩, ?_⟩ <;> dsimp only <;> decide

/-- The two processor-`1` jobs run on `[0, 1)` and `[1, 2)`, the third on `[0, 1)`. -/
private theorem three_two_feasible : ThreeProcessorUnitNoWaitJobShopFeasible (three 2) :=
  ⟨startsOf [[0], [1], [0]] (three 2), by decide, by decide, by decide, by decide⟩

/-- Deadline `1` needs both processor-`1` jobs to start at `0`, which one processor cannot do. -/
private theorem three_one_infeasible : ¬ ThreeProcessorUnitNoWaitJobShopFeasible (three 1) := by
  rintro ⟨σ, hinj, -, -, hd⟩
  have a := hd ⟨0, by decide⟩ ⟨0, by decide⟩ rfl
  have b := hd ⟨1, by decide⟩ ⟨0, by decide⟩ rfl
  change σ ⟨⟨0, by decide⟩, ⟨0, by decide⟩⟩ + 1 ≤ 1 at a
  change σ ⟨⟨1, by decide⟩, ⟨0, by decide⟩⟩ + 1 ≤ 1 at b
  exact absurd (hinj ⟨⟨0, by decide⟩, ⟨0, by decide⟩⟩ ⟨⟨1, by decide⟩, ⟨0, by decide⟩⟩ rfl
    (by omega)) (by decide)

/-- The decision problem accepts the encoding of `three 2`. -/
example : threeProcessorUnitNoWaitJobShopDec (bitEncode (three 2)) = true := by
  simp [threeProcessorUnitNoWaitJobShopDec, bitDecode_bitEncode, three_wellFormed,
    three_two_feasible]

/-- It rejects the encoding of the well-formed instance `three 1`. -/
example : WellFormed (three 1) ∧
    threeProcessorUnitNoWaitJobShopDec (bitEncode (three 1)) = false := by
  refine ⟨three_wellFormed (by decide), ?_⟩
  simp [threeProcessorUnitNoWaitJobShopDec, bitDecode_bitEncode, three_one_infeasible]

/-- No wait: the second task of a job starts exactly when the first ends. Starting it one unit
later breaks the no-wait condition, though the ordinary job order allows it. -/
example :
    ¬ ∀ j (k k' : Fin (([[(1, 1), (1, 2)]] : List (List (ℕ × ℕ))).get j).length),
      k'.1 = k.1 + 1 →
        startsOf [[0, 2]] (3, [[(1, 1), (1, 2)]], 3) ⟨j, k'⟩ =
          startsOf [[0, 2]] (3, [[(1, 1), (1, 2)]], 3) ⟨j, k⟩ +
            taskLength (3, [[(1, 1), (1, 2)]], 3) ⟨j, k⟩ := by
  decide

/-- The no-wait schedule of a two-task job: start times `0` and `1`, done by `2`. -/
example : ThreeProcessorUnitNoWaitJobShopFeasible (3, [[(1, 1), (1, 2)]], 2) :=
  ⟨startsOf [[0, 1]] _, by decide, by decide, by decide, by decide⟩

/-- Malformed: one task of length `2`. A schedule exists, so the unit-length condition is what
rejects the instance. -/
example : ThreeProcessorUnitNoWaitJobShopFeasible (3, [[(2, 1)]], 2) ∧
    ¬ WellFormed (3, [[(2, 1)]], 2) ∧
    threeProcessorUnitNoWaitJobShopDec
      (bitEncode ((3, [[(2, 1)]], 2) : JobShopSchedulingInstance)) = false := by
  have hw : ¬ WellFormed (3, [[(2, 1)]], 2) := fun h => by
    simpa using h.2
  refine ⟨⟨startsOf [[0]] _, by decide, by decide, by decide, by decide⟩, hw, ?_⟩
  simp [threeProcessorUnitNoWaitJobShopDec, bitDecode_bitEncode, hw]

/-- Malformed: two processors instead of three. -/
example : ¬ WellFormed (2, [[(1, 1)], [(1, 1)], [(1, 2)]], 2) :=
  fun h => absurd h.1.2.1 (by decide)

/-- A lone continuation bit is a truncated instance encoding. -/
example : threeProcessorUnitNoWaitJobShopDec [true] = false := by
  have h : bitDecode (α := JobShopSchedulingInstance) [true] = none := rfl
  simp [threeProcessorUnitNoWaitJobShopDec, h]

end MetaMathlibExt.Complexity.NPComplete.ThreeProcessorUnitNoWaitJobShop
