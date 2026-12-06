/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.KurodokoDefs
import Mathlib.Tactic.IntervalCases

namespace MetaMathlibExt.Complexity.NPComplete.Kurodoko

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoded instance exactly when it is well formed and feasible. -/
private theorem dec_bitEncode (i : KurodokoInstance) :
    kurodokoDec (bitEncode i) = true ↔ WellFormed i ∧ KurodokoFeasible i := by
  simp [kurodokoDec, bitDecode_bitEncode]

/-- Short name for the instance type. -/
private abbrev Inst : Type := KurodokoInstance

/-- A graph on a type with at most one element is preconnected. -/
private theorem preconnected_of_subsingleton {α : Type*} [Subsingleton α] (G : SimpleGraph α) :
    G.Preconnected := fun a b => by rw [Subsingleton.elim a b]

/-- A `1 × 1` board whose only square shows `1`. -/
private abbrev yes : KurodokoInstance := (1, 1, [((0, 0), 1)])

/-- A `1 × 2` board whose two squares both show `1`. -/
private abbrev no : KurodokoInstance := (2, 1, [((0, 0), 1), ((0, 1), 1)])

/-- With no black squares the clue square sees itself and nothing else. -/
private theorem yes_feasible : KurodokoFeasible yes := by
  refine ⟨∅, fun _ _ _ _ h => by simp at h, fun _ h => by simp at h, ?_, ?_⟩
  · have : Subsingleton {v : Fin yes.2.1 × Fin yes.1 | v ∉ (∅ : Finset _)} :=
      ⟨fun a b => Subtype.ext (Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _))⟩
    exact preconnected_of_subsingleton _
  · intro q hq v hv
    simp only [List.mem_singleton] at hq
    subst hq
    revert v
    decide

/-- The decision problem accepts `yes`. -/
example : kurodokoDec (bitEncode yes) = true :=
  (dec_bitEncode _).2 ⟨by unfold WellFormed; decide, yes_feasible⟩

/-- Both squares carry clues, so neither is black, and each then sees both: a count of `2`. -/
private theorem no_infeasible : ¬ KurodokoFeasible no := by
  rintro ⟨B, hwhite, -, -, hcount⟩
  have hB : B = ∅ := by
    refine Finset.eq_empty_of_forall_notMem fun v hv => ?_
    obtain ⟨⟨r, hr⟩, ⟨c, hc⟩⟩ := v
    obtain rfl : r = 0 := by change r < 1 at hr; omega
    change c < 2 at hc
    interval_cases c
    · exact hwhite ((0, 0), 1) (by simp) _ rfl hv
    · exact hwhite ((0, 1), 1) (by simp) _ rfl hv
  subst hB
  have := hcount ((0, 0), 1) (by simp) (⟨0, by decide⟩, ⟨0, by decide⟩) rfl
  revert this
  decide

/-- It rejects the well-formed instance `no`. -/
example : WellFormed no ∧ kurodokoDec (bitEncode no) = false :=
  ⟨by unfold WellFormed; decide, by simp [kurodokoDec, bitDecode_bitEncode, no_infeasible]⟩

/-- A clue outside the board names no square, so it constrains nothing and the board is
feasible; it is malformed. -/
example : KurodokoFeasible ((1, 1, [((5, 5), 1)]) : Inst) ∧
    kurodokoDec (bitEncode ((1, 1, [((5, 5), 1)]) : Inst)) = false := by
  have hw : ¬ WellFormed ((1, 1, [((5, 5), 1)]) : Inst) := by unfold WellFormed; decide
  refine ⟨⟨∅, fun _ _ _ _ h => by simp at h, fun _ h => by simp at h, ?_, ?_⟩,
    by simp [kurodokoDec, bitDecode_bitEncode, hw]⟩
  · have : Subsingleton {v : Fin 1 × Fin 1 | v ∉ (∅ : Finset (Fin 1 × Fin 1))} :=
      ⟨fun a b => Subtype.ext (Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _))⟩
    exact preconnected_of_subsingleton _
  · intro q hq v hv
    simp only [List.mem_singleton] at hq
    subst hq
    obtain ⟨⟨r, hr⟩, ⟨c, hc⟩⟩ := v
    simp only [Prod.mk.injEq] at hv
    omega

/-- A clue `0`, a clue above `w + h - 1`, or two clues on one square are malformed. -/
example : ¬ WellFormed ((1, 1, [((0, 0), 0)]) : Inst) ∧
    ¬ WellFormed ((1, 1, [((0, 0), 2)]) : Inst) ∧
    ¬ WellFormed ((2, 1, [((0, 0), 1), ((0, 0), 2)]) : Inst) := by
  unfold WellFormed; decide

/-- A lone continuation bit is a truncated instance encoding. -/
example : kurodokoDec [true] = false := by
  have h : bitDecode (α := KurodokoInstance) [true] = none := rfl
  simp [kurodokoDec, h]

end MetaMathlibExt.Complexity.NPComplete.Kurodoko
