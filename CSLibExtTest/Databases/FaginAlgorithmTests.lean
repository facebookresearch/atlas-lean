/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Databases.FaginAlgorithm
public import Mathlib.Data.Fin.Rev
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum

/-!
# Tests for Fagin's algorithm

* The database `D` of the threshold algorithm tests: three objects `0, 1, 2` under two
  attributes, with grades `(1, 0)`, `(1/2, 3/4)` and `(0, 1)`; list `0` reads `0, 1, 2` and list
  `1` reads `2, 1, 0`; the aggregation function `t` is the sum. For `k = 1`, no object has been
  seen in both lists after round 1, object `1` has after round 2, and `{1}`, a top-1 choice among
  the objects seen then, is a top-1 answer.
* Monotonicity is needed: in the database `E` both lists read `0, 1, 2` with grades `1, 1/2, 0`,
  so for `k = 1` FA stops after round 1 with `{0}`; for the aggregation function `-(x₀ + x₁)`,
  which is not monotone, `{0}` is not a top-1 answer.
* With no list (`D₀`) no object is ever seen in every list, so for `k = 1` FA never stops: the
  hypothesis `0 < m` of `le_card_seenAll` is needed.
-/

@[expose] public section

namespace Cslib.Databases.FaginAlgorithmTests

open Cslib.Databases GradedLists

-- Statement pins.
example {α : Type*} {N m : ℕ} [DecidableEq α] (D : GradedLists α N m) {t : (Fin m → ℝ) → ℝ}
    (ht : MonotoneOn t (Set.Icc 0 1)) {d k : ℕ} (hk : k ≤ (D.seenAll d).card) {Y : Finset α}
    (hY : IsTopKAmong (D.aggregate t) k (D.seen d) Y) : IsTopK (D.aggregate t) k Y :=
  isTopK_of_le_card_seenAll ht hk hY

example {α : Type*} {N m : ℕ} [DecidableEq α] (D : GradedLists α N m) (hm : 0 < m) {k : ℕ}
    (hk : k ≤ N) : k ≤ (D.seenAll N).card :=
  le_card_seenAll hm hk

/-! ### A monotone aggregation function -/

/-- The grades: row `i` lists the grades of the objects `0, 1, 2` under attribute `i`. -/
noncomputable def grades : Fin 2 → Fin 3 → ℝ := ![![1, 1 / 2, 0], ![0, 3 / 4, 1]]

/-- List `0` reads the objects in the order `0, 1, 2`, and list `1` in the order `2, 1, 0`. -/
def lists : Fin 2 → Fin 3 ≃ Fin 3 := ![Equiv.refl _, Fin.revPerm]

/-- The example database `D`. -/
noncomputable def D : GradedLists (Fin 3) 3 2 where
  grade := grades
  grade_mem_Icc := by
    intro i x
    fin_cases i <;> fin_cases x <;> norm_num [grades]
  list := lists
  antitone_grade := by
    intro i p q hpq
    fin_cases i <;> fin_cases p <;> fin_cases q <;>
      simp_all [grades, lists, Fin.le_def, Fin.rev] <;> norm_num
  nonempty_equiv_fin := ⟨Equiv.refl _⟩

/-- The sum of the two grades. -/
def t : (Fin 2 → ℝ) → ℝ := fun x => x 0 + x 1

theorem t_monotoneOn : MonotoneOn t (Set.Icc 0 1) :=
  fun _ _ _ _ hab => add_le_add (hab 0) (hab 1)

theorem aggregate_eq (x : Fin 3) : D.aggregate t x = ![1, 5 / 4, 1] x := by
  fin_cases x <;> norm_num [aggregate, D, grades, t]

-- After round 1 no object has been seen in both lists, so FA does not stop then.
example : D.seenAll 1 = ∅ := by
  ext x
  fin_cases x <;> simp [mem_seenAll, mem_seen, D, lists, Fin.rev]

theorem seen_two : D.seen 2 = Finset.univ := by
  ext x
  fin_cases x <;> simp [mem_seen, D, lists]

-- After round 2 object `1` has been seen in both lists, so FA stops for `k = 1`.
theorem one_le_card_seenAll_two : 1 ≤ (D.seenAll 2).card :=
  Finset.card_pos.mpr ⟨1, by simp [mem_seenAll, mem_seen, D, lists, Fin.rev]⟩

-- `{1}` is a top-1 choice among the objects seen after round 2, hence a top-1 answer.
example : IsTopK (D.aggregate t) 1 {1} := by
  refine isTopK_of_le_card_seenAll t_monotoneOn one_le_card_seenAll_two ⟨?_, ?_, ?_⟩
  · rw [seen_two]
    exact Finset.subset_univ _
  · simp [seen_two]
  · intro y hy z _ hz
    rw [Finset.mem_singleton] at hy hz
    subst hy
    fin_cases z
    · norm_num [aggregate_eq]
    · exact (hz rfl).elim
    · norm_num [aggregate_eq]

/-! ### Monotonicity is needed -/

/-- The grades of `E`: both attributes grade the objects `0, 1, 2` as `1, 1/2, 0`. -/
noncomputable def gradesE : Fin 2 → Fin 3 → ℝ := ![![1, 1 / 2, 0], ![1, 1 / 2, 0]]

/-- The database `E`: both lists read the objects in the order `0, 1, 2`. -/
noncomputable def E : GradedLists (Fin 3) 3 2 where
  grade := gradesE
  grade_mem_Icc := by
    intro i x
    fin_cases i <;> fin_cases x <;> norm_num [gradesE]
  list := fun _ => Equiv.refl _
  antitone_grade := by
    intro i p q
    fin_cases i <;> fin_cases p <;> fin_cases q <;> norm_num [gradesE, Fin.le_def]
  nonempty_equiv_fin := ⟨Equiv.refl _⟩

/-- Minus the sum of the two grades, which is not monotone. -/
def s : (Fin 2 → ℝ) → ℝ := fun x => -(x 0 + x 1)

theorem seen_one_E : E.seen 1 = {0} := by
  ext x
  fin_cases x <;> simp [mem_seen, E]

-- For `k = 1` FA stops after round 1 and may return `{0}`, but `{0}` is not a top-1 answer for
-- `s`: object `2` has aggregate grade `0 > -2`.
example : 1 ≤ (E.seenAll 1).card ∧ IsTopKAmong (E.aggregate s) 1 (E.seen 1) {0} ∧
    ¬ IsTopK (E.aggregate s) 1 {0} := by
  refine ⟨Finset.card_pos.mpr ⟨0, by simp [mem_seenAll, mem_seen, E]⟩, ?_, ?_⟩
  · rw [seen_one_E]
    exact ⟨subset_rfl, by simp, fun _ _ _ hz hzy => absurd hz hzy⟩
  · intro h
    have := h.2 0 (by simp) 2 (by decide)
    norm_num [aggregate, E, gradesE, s] at this

/-! ### No lists -/

/-- One object and no attributes. -/
def D₀ : GradedLists (Fin 1) 1 0 where
  grade := Fin.elim0
  grade_mem_Icc := fun i => Fin.elim0 i
  list := Fin.elim0
  antitone_grade := fun i => Fin.elim0 i
  nonempty_equiv_fin := ⟨Equiv.refl _⟩

-- With no list no object is seen, so for `k = 1` FA never stops.
example (d : ℕ) : D₀.seenAll d = ∅ := by
  have hseen : D₀.seen d = ∅ := by
    ext x
    simp [mem_seen]
  simp [seenAll, hseen]

end Cslib.Databases.FaginAlgorithmTests
