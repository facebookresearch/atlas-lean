/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.PopulationGenetics.SimBAHillClimbing
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.NormNum

/-!
# Tests for hill climbing on the signed cost graph

The worked example of Parida and Haiminen (2015, Figure 3): `22` rows, two assigned columns and
targets `G = (3, -2)`. The signed cost graph has the five edges of Figure 3(a), and the two moves
`Move(10 → 01, 2)` and `Move(10 → 00, 1)` give the counts of Figures 3(b) and 3(c), keep the minor
allele frequency `8/22`, and change `22 D^obs_1` by `3` and `22 D^obs_2` by `-2`, the targets.
The signed cost graph for targets `(+, +)` has the five edges of Figure 2, a target `0` forbids
every edge that changes its coordinate, and no move of three `1`s exists where only two rows hold
a `1` to move.
-/

namespace Domains.Biology.PopulationGenetics.SimBA

/-! ### The signed cost graph -/

-- Figure 3(a): for targets `(3, -2)` the signed cost graph has five edges.
example :
    (Finset.univ.filter fun p : (Fin 2 → Fin 2) × (Fin 2 → Fin 2) =>
        (signedCostGraph ![3, -2]).Adj p.1 p.2) =
      {(![1, 0], ![0, 1]), (![1, 0], ![0, 0]), (![1, 1], ![0, 1]), (![0, 0], ![0, 1]),
        (![1, 0], ![1, 1])} := by
  decide

-- Figure 2: for targets `(+, +)` the signed cost graph has five edges.
example :
    (Finset.univ.filter fun p : (Fin 2 → Fin 2) × (Fin 2 → Fin 2) =>
        (signedCostGraph ![1, 1]).Adj p.1 p.2) =
      {(![1, 1], ![0, 1]), (![1, 1], ![1, 0]), (![1, 1], ![0, 0]), (![0, 1], ![0, 0]),
        (![1, 0], ![0, 0])} := by
  decide

-- A target `0` forbids every edge that changes its coordinate.
example : ¬(signedCostGraph ![0, 5]).Adj ![1, 1] ![0, 1] ∧
    (signedCostGraph ![0, 5]).Adj ![0, 1] ![0, 0] := by
  decide

/-! ### The worked example of Figure 3 -/

-- The input rows: `110` twice, `111` once, `100` three times, `101` twice, `000` five times,
-- `001` three times, `010` four times and `011` twice.
private def row (i : Fin 22) : Fin 2 × Fin 2 × Fin 2 :=
  if i.val < 2 then (1, 1, 0) else if i.val < 3 then (1, 1, 1) else if i.val < 6 then (1, 0, 0)
  else if i.val < 8 then (1, 0, 1) else if i.val < 13 then (0, 0, 0)
  else if i.val < 16 then (0, 0, 1) else if i.val < 20 then (0, 1, 0) else (0, 1, 1)

private def M (i : Fin 22) : Fin 2 → Fin 2 := ![(row i).1, (row i).2.1]

private def y₀ (i : Fin 22) : Fin 2 := (row i).2.2

-- After `Move(10 → 01, 2)`, through the rows `3, 4` and `20, 21`.
private def y₁ (i : Fin 22) : Fin 2 :=
  if i.val = 3 ∨ i.val = 4 then 1 else if i.val = 20 ∨ i.val = 21 then 0 else y₀ i

-- After `Move(10 → 00, 1)`, through the rows `5` and `13`.
private def y₂ (i : Fin 22) : Fin 2 := if i.val = 5 then 1 else if i.val = 13 then 0 else y₁ i

private theorem move₁ : IsMove M ![1, 0] ![0, 1] 2 y₀ y₁ :=
  ⟨{3, 4}, {20, 21}, by decide, by decide, by decide, by decide, by decide⟩

private theorem move₂ : IsMove M ![1, 0] ![0, 0] 1 y₁ y₂ :=
  ⟨{5}, {13}, by decide, by decide, by decide, by decide, by decide⟩

-- Both moves follow edges of the signed cost graph for the targets `(3, -2)`.
example : (signedCostGraph ![3, -2]).Adj ![1, 0] ![0, 1] ∧
    (signedCostGraph ![3, -2]).Adj ![1, 0] ![0, 0] := by
  decide

-- The counts of Figure 3(a), with `n₀ = 14` and `n₁ = 8`.
example : zeroCount M y₀ ![1, 0] = 3 ∧ oneCount M y₀ ![1, 0] = 2 ∧ zeroCount M y₀ ![0, 1] = 4 ∧
    oneCount M y₀ ![0, 1] = 2 ∧ onesCount y₀ = 8 := by
  decide

-- The counts of Figure 3(b) and 3(c), as Eq. (8) gives them.
example : zeroCount M y₁ ![1, 0] = 1 ∧ oneCount M y₁ ![1, 0] = 4 ∧ zeroCount M y₁ ![0, 1] = 6 ∧
    oneCount M y₁ ![0, 1] = 0 := by
  decide

example : zeroCount M y₂ ![1, 0] = 0 ∧ oneCount M y₂ ![1, 0] = 5 ∧ zeroCount M y₂ ![0, 0] = 6 ∧
    oneCount M y₂ ![0, 0] = 2 := by
  decide

example : (zeroCount M y₁ ![1, 0] : ℤ) = zeroCount M y₀ ![1, 0] - 2 := by
  rw [move₁.zeroCount_eq]
  decide

-- No move of three `1`s from rows with pattern `01` exists: only two of them hold a `1`.
example : ¬∃ y, IsMove M ![1, 0] ![0, 1] 3 y₀ y := by
  rw [exists_isMove_iff]
  decide

-- The minor allele frequency stays `8/22`.
example : alleleFreq y₂ = 8 / 22 := by
  have h := ((signedCostGraph_acyclic_and_move_invariants M ![3, -2]).2.2.1 y₀ y₂
    ((Relation.ReflTransGen.single ⟨_, _, _, move₁⟩).tail ⟨_, _, _, move₂⟩)).2
  rw [h, alleleFreq, show onesCount y₀ = 8 by decide]
  norm_num

-- Eq. (5) at the start: `D^obs_1 = (22 · (8/22) · (14/22) - 5) / 22 = 1/242`.
example : observedLD M y₀ 0 = 1 / 242 := by
  rw [observedLD_eq_counts M y₀ 0 (by norm_num), alleleFreq,
    show onesCount y₀ = 8 by decide,
    show (Finset.univ.filter fun i => M i 0 = 1).card = 8 by decide,
    show (Finset.univ.filter fun i => M i 0 = 1 ∧ y₀ i = 0).card = 5 by decide]
  norm_num

-- The two moves change `22 D^obs_1` by `3` and `22 D^obs_2` by `-2`: the targets are met exactly.
example : 22 * observedLD M y₂ 0 = 22 * observedLD M y₀ 0 + 3 ∧
    22 * observedLD M y₂ 1 = 22 * observedLD M y₀ 1 - 2 := by
  have h := (signedCostGraph_acyclic_and_move_invariants M ![3, -2]).2.2.2 (by norm_num)
  have h₁ := h.2 _ _ _ _ _ move₁
  have h₂ := h.2 _ _ _ _ _ move₂
  push_cast at h₁ h₂
  refine ⟨?_, ?_⟩
  · rw [h₂ 0, h₁ 0]
    norm_num [cost]
    ring
  · rw [h₂ 1, h₁ 1]
    norm_num [cost]
    ring

-- The signed cost graph has no cycle through `10`.
example : ¬Relation.TransGen (signedCostGraph ![3, -2]).Adj ![1, 0] ![1, 0] :=
  (signedCostGraph_acyclic_and_move_invariants M ![3, -2]).1 _

end Domains.Biology.PopulationGenetics.SimBA
