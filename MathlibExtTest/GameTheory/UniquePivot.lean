/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.UniquePivot
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.NormNum

open Finset MathlibExt.GameTheory.ShapleyValue MathlibExt.GameTheory.SimpleGame
open MathlibExt.GameTheory.WeightedVoting

namespace MathlibExtTest.GameTheory.UniquePivot

/-- The order `0, 1, 2`. -/
def ord012 : Fin (Fintype.card (Fin 3)) ≃ Fin 3 := finCongr (Fintype.card_fin 3)

theorem pred_ord012 :
    predecessors ord012 0 = ∅ ∧ predecessors ord012 1 = {0} ∧ predecessors ord012 2 = {0, 1} := by
  decide

/-! ### The quota-three game with weights `(2, 1, 1)` -/

/-- `[3; 2, 1, 1]`: a coalition wins when its weight reaches `3`. -/
noncomputable def veto : CoopGame (Fin 3) := weightedGame ![2, 1, 1] 3 (by norm_num)

theorem veto_quota : 3 ≤ ∑ i, (![2, 1, 1] : Fin 3 → ℕ) i := by decide

-- Every order has exactly one pivotal voter, by the theorem.
example (e : Fin (Fintype.card (Fin 3)) ≃ Fin 3) :
    ∃! i, IsPivotal veto ↑(predecessors e i) i :=
  existsUnique_isPivotal_weightedGame veto_quota e

-- In the order `0, 1, 2` it is voter `1`: `w({0}) = 2 < 3 ≤ 2 + 1`.
theorem veto_pivot_one : IsPivotal veto ↑(predecessors ord012 1) 1 := by
  rw [veto, isPivotal_weightedGame_coe_iff_of_notMem (notMem_predecessors_self _ _),
    pred_ord012.2.1]
  decide

-- So neither other voter is pivotal in that order, although voter `2` also completes a
-- winning coalition.
example : ¬ IsPivotal veto ↑(predecessors ord012 0) 0 ∧
    ¬ IsPivotal veto ↑(predecessors ord012 2) 2 := by
  obtain ⟨i, -, huniq⟩ := existsUnique_isPivotal_weightedGame veto_quota ord012 (hq := by norm_num)
  have h1 := huniq 1 veto_pivot_one
  exact ⟨fun h => absurd ((huniq 0 h).trans h1.symm) (by decide),
    fun h => absurd ((huniq 2 h).trans h1.symm) (by decide)⟩

-- The same in the voters' arithmetic: exactly one voter crosses the quota.
example : ∃! i, ∑ j ∈ predecessors ord012 i, (![2, 1, 1] : Fin 3 → ℕ) j < 3 ∧
    3 ≤ ∑ j ∈ predecessors ord012 i, (![2, 1, 1] : Fin 3 → ℕ) j + (![2, 1, 1] : Fin 3 → ℕ) i :=
  existsUnique_quota_crossing (by norm_num) veto_quota ord012

-- The pivot counts of the three voters add up to `3! = 6`.
example : ∑ i, (pivotalOrders veto i).card = 6 := by
  unfold veto
  rw [sum_card_pivotalOrders (isSimple_weightedGame_iff.mpr veto_quota) monotone_weightedGame]
  decide

/-! ### Boundary quotas -/

-- A quota equal to the total weight: only the last voter of an order is pivotal.
example : IsPivotal (weightedGame ![2, 1, 1] 4 (by norm_num)) ↑(predecessors ord012 2) 2 := by
  rw [isPivotal_weightedGame_coe_iff_of_notMem (notMem_predecessors_self _ _), pred_ord012.2.2]
  decide

-- A quota above the total weight: no coalition wins, so no order has a pivotal voter.
example (e : Fin (Fintype.card (Fin 3)) ≃ Fin 3) :
    ¬ ∃ i, IsPivotal (weightedGame ![2, 1, 1] 5 (by norm_num)) ↑(predecessors e i) i := by
  rintro ⟨i, hi⟩
  rw [isPivotal_weightedGame_coe_iff_of_notMem (notMem_predecessors_self _ _)] at hi
  have hle : ∑ j ∈ predecessors e i, (![2, 1, 1] : Fin 3 → ℕ) j + (![2, 1, 1] : Fin 3 → ℕ) i ≤
      ∑ j, (![2, 1, 1] : Fin 3 → ℕ) j := by
    rw [add_comm, ← sum_insert (notMem_predecessors_self e i)]
    exact sum_le_sum_of_subset (subset_univ _)
  have htot : ∑ j, (![2, 1, 1] : Fin 3 → ℕ) j = 4 := by decide
  have := hi.2.trans hle
  omega

/-! ### Without monotonicity an order can have two pivots -/

open Classical in
/-- A nonmonotone simple game: `{0}` and the grand coalition win, `{0, 1}` loses. -/
noncomputable def bumpy : CoopGame (Fin 3) where
  charFun S := if S = ↑({0} : Finset (Fin 3)) ∨ S = ↑(univ : Finset (Fin 3)) then 1 else 0
  empty := by
    rw [ite_eq_right_iff]
    rintro (h | h)
    · exact absurd (coe_eq_empty.mp h.symm) (by decide)
    · exact absurd (coe_eq_empty.mp h.symm) (by decide)

open Classical in
theorem bumpy_coe (T : Finset (Fin 3)) :
    bumpy.charFun ↑T = if T = {0} ∨ T = univ then 1 else 0 := by
  simp only [bumpy, coe_inj]

theorem isSimple_bumpy : IsSimple bumpy where
  zeroOne S := by
    simp only [bumpy]
    split_ifs <;> simp
  grand := by
    rw [← coe_univ, bumpy_coe]
    simp

theorem not_monotone_bumpy : ¬ Monotone bumpy.charFun := by
  intro h
  have := h (coe_subset.mpr (show ({0} : Finset (Fin 3)) ⊆ {0, 1} by decide))
  rw [bumpy_coe, bumpy_coe] at this
  simp (config := { decide := true }) at this
  norm_num at this

-- Existence still holds, by the theorem.
example (e : Fin (Fintype.card (Fin 3)) ≃ Fin 3) : ∃ i, IsPivotal bumpy ↑(predecessors e i) i :=
  exists_isPivotal_predecessors isSimple_bumpy e

-- But in the order `0, 1, 2`, both voter `0` and voter `2` are pivotal.
example : IsPivotal bumpy ↑(predecessors ord012 0) 0 ∧
    IsPivotal bumpy ↑(predecessors ord012 2) 2 := by
  obtain ⟨h0, -, h2⟩ := pred_ord012
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [h0, bumpy_coe]; simp (config := { decide := true })
  · rw [h0, ← coe_insert, bumpy_coe]; simp (config := { decide := true })
  · rw [h2, bumpy_coe]; simp (config := { decide := true })
  · rw [h2, ← coe_insert, bumpy_coe]; simp (config := { decide := true })

end MathlibExtTest.GameTheory.UniquePivot
