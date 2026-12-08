/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.MinimizingDummyActivitiesPertDefs
import Mathlib.Tactic.FinCases

namespace MetaMathlibExt.Complexity.NPComplete.MinimizingDummyActivitiesPert

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoded instance exactly when it is well formed and feasible. -/
private theorem dec_bitEncode (i : MinimizingDummyActivitiesInstance) :
    minimizingDummyActivitiesDec (bitEncode i) = true ↔
      WellFormed i ∧ MinimizingDummyActivitiesFeasible i := by
  simp [minimizingDummyActivitiesDec, bitDecode_bitEncode]

/-- The instance type. -/
private abbrev Inst : Type := MinimizingDummyActivitiesInstance

/-- The arc relation of the one-arc network `0 → 1`. -/
private abbrev R : Fin 2 → Fin 2 → Prop := fun a b => (a, b) ∈ ({(0, 1)} : Finset (Fin 2 × Fin 2))

/-- Every nonempty path of the one-arc network is the arc `0 → 1`. -/
private theorem transGen_R {a b : Fin 2} (h : Relation.TransGen R a b) : a = 0 ∧ b = 1 := by
  induction h with
  | single h => simpa using h
  | tail _ h ih =>
    simp only [R, Finset.mem_singleton, Prod.mk.injEq] at h
    exact absurd (ih.2.symm.trans h.1) (by decide)

/-- A graph without arcs has no nonempty path. -/
private theorem no_path (n K : ℕ) (u v : Fin n) :
    ¬ Relation.TransGen (Graph ((n, [], K) : Inst)).Adj u v := fun h => by
  obtain ⟨c, hc, -⟩ := Relation.TransGen.head'_iff.1 h
  exact absurd hc (by simp [Graph])

/-- One task without precedences is the single arc `0 → 1`, with no dummy activity. -/
private theorem one_feasible (K : ℕ) :
    MinimizingDummyActivitiesFeasible ((1, [], K) : Inst) := by
  refine ⟨2, fun _ => 0, fun _ => 1, {(0, 1)}, fun e => ?_, fun _ => by simp,
    fun a b _ => Subsingleton.elim a b, by simp, fun x h => ?_, fun u v => ?_⟩
  · fin_cases e
    · exact ⟨0, Or.inl rfl⟩
    · exact ⟨0, Or.inr rfl⟩
  · have := transGen_R h
    exact absurd (this.1.symm.trans this.2) (by decide)
  · refine iff_of_false (fun h => ?_) (no_path 1 K u v)
    rcases Relation.reflTransGen_iff_eq_or_transGen.1 h with h | h
    · simp at h
    · exact absurd (transGen_R h).1 (by simp)

/-- One task without precedences needs no dummy activity: accepted with `K = 1`. -/
example : minimizingDummyActivitiesDec (bitEncode ((1, [], 1) : Inst)) = true :=
  (dec_bitEncode _).2 ⟨⟨by simp, by simp, fun v => no_path 1 1 v v, Nat.one_pos, le_rfl⟩,
    one_feasible 1⟩

/-- `K` may not exceed the number of tasks, although a larger bound is met just as well. -/
example : MinimizingDummyActivitiesFeasible ((1, [], 2) : Inst) ∧
    ¬ WellFormed ((1, [], 2) : Inst) :=
  ⟨one_feasible 2, fun h => absurd h.2.2.2.2 (by decide)⟩

/-- A precedence of a task on itself is a cycle, so it is malformed. -/
example : ¬ WellFormed ((1, [(0, 0)], 1) : Inst) := fun h =>
  h.2.2.1 0 (.single (by simp [Graph]))

/-- An arc endpoint outside the tasks is malformed. -/
example : ¬ WellFormed ((1, [(0, 1)], 1) : Inst) := fun h =>
  absurd (h.2.1 (0, 1) (List.mem_singleton_self _)).2 (by decide)

/-- A lone continuation bit is a truncated instance encoding. -/
example : minimizingDummyActivitiesDec [true] = false := by
  have h : bitDecode (α := MinimizingDummyActivitiesInstance) [true] = none := rfl
  simp [minimizingDummyActivitiesDec, h]

end MetaMathlibExt.Complexity.NPComplete.MinimizingDummyActivitiesPert
