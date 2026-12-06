/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.BusOutDefs
import Mathlib.Tactic.FinCases

namespace MetaMathlibExt.Complexity.NPComplete.BusOut

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoded instance exactly when it is well formed and feasible. -/
private theorem dec_bitEncode (i : BusOutInstance) :
    busOutDec (bitEncode i) = true ↔ WellFormed i ∧ BusOutFeasible i := by
  simp [busOutDec, bitDecode_bitEncode]

/-- One bus of color `0` and capacity `1`, one passenger of color `0`, and one spot. -/
private abbrev one : BusOutInstance := ([(0, 1)], [], [0], 1)

/-- Bus `0` (color `0`) is blocked by bus `1` (color `1`); passengers `0, 1`; one spot. -/
private abbrev stuck : BusOutInstance := ([(0, 1), (1, 1)], [(0, 1)], [0, 1], 1)

/-- Dispatch the one bus, then board the one passenger. -/
private theorem one_feasible : BusOutFeasible one := by
  refine Relation.ReflTransGen.head (b := (Finset.univ.erase 0, [0], [some (0, 1)]))
    (Or.inr ⟨fun ⟨x, q, _, j, k, hj⟩ => ?_, 0, Finset.mem_univ _,
      fun v _ h => by simp [Blocks] at h, 0, rfl, rfl⟩)
    (Relation.ReflTransGen.single (Or.inl ⟨0, [], 0, 0, rfl, rfl, by decide⟩))
  rcases j with _ | j <;> simp at hj

/-- The blocking edges of `stuck` join only bus `0` to bus `1`. -/
private theorem stuck_blocks {u v : Fin stuck.1.length} (h : Blocks stuck u v) :
    (u : ℕ) = 0 ∧ (v : ℕ) = 1 := by
  simpa [Blocks] using h

/-- In `stuck` only bus `1` can leave first; it takes the spot, the first passenger has color
`0`, and nothing else can happen. -/
private theorem stuck_not_feasible : ¬ BusOutFeasible stuck := by
  intro h
  rcases Relation.ReflTransGen.cases_head h with h0 | ⟨c, hstep, hrest⟩
  · simp at h0
  rcases hstep with ⟨x, q, j, k, hq, hj, -⟩ | ⟨-, u, -, hu, j, hj, rfl⟩
  · rcases j with _ | j <;> simp at hj
  have hu1 : u = ⟨1, by decide⟩ := by
    fin_cases u
    · exact absurd (by simp [Blocks]) (hu ⟨1, by decide⟩ (Finset.mem_univ _))
    · rfl
  obtain rfl : j = 0 := by rcases j with _ | j <;> simp_all
  subst hu1
  rcases Relation.ReflTransGen.cases_head hrest with h1 | ⟨c', hstep', -⟩
  · simp at h1
  rcases hstep' with ⟨x, q, j, k, hq, hj, -⟩ | ⟨-, u, -, -, j, hj, -⟩
  · simp only [List.cons.injEq] at hq
    obtain ⟨rfl, -⟩ := hq
    rcases j with _ | j <;> simp at hj
  · rcases j with _ | j <;> simp at hj

/-- The congestion graph of `stuck` has no cycle. -/
private theorem stuck_acyclic (u : Fin stuck.1.length) :
    ¬ Relation.TransGen (Blocks stuck) u u := by
  intro h
  have key : ∀ a b, Relation.TransGen (Blocks stuck) a b → (a : ℕ) = 0 ∧ (b : ℕ) = 1 := by
    intro a b hab
    induction hab with
    | single h => exact stuck_blocks h
    | tail _ h ih => exact absurd (stuck_blocks h).1 (by rw [ih.2]; decide)
  have := key u u h
  omega

/-- The decision problem accepts one bus taking its one passenger. -/
example : busOutDec (bitEncode one) = true := by
  refine (dec_bitEncode _).2 ⟨⟨by simp, fun u h => ?_, by simp, by decide, fun x => ?_⟩,
    one_feasible⟩
  · cases h with
    | single h => simp [Blocks] at h
    | tail _ h => simp [Blocks] at h
  · by_cases hx : x = 0 <;> simp [hx, eq_comm]

/-- It rejects `stuck`, a well-formed instance where the blocking order fills the one spot with
the wrong color. -/
example : WellFormed stuck ∧ busOutDec (bitEncode stuck) = false := by
  refine ⟨⟨by decide, stuck_acyclic, by simp, by decide, fun x => ?_⟩, by
    simp [busOutDec, bitDecode_bitEncode, stuck_not_feasible]⟩
  rcases x with _ | _ | x <;> simp

/-- It rejects the empty instance with no spot: it is already the empty configuration, and only
the requirement of a positive number of spots rejects it. -/
example : BusOutFeasible (([], [], [], 0) : BusOutInstance) ∧
    busOutDec (bitEncode (([], [], [], 0) : BusOutInstance)) = false := by
  have hw : ¬ WellFormed (([], [], [], 0) : BusOutInstance) := fun h =>
    absurd h.2.2.2.1 (by decide)
  refine ⟨?_, by simp [busOutDec, bitDecode_bitEncode, hw]⟩
  unfold BusOutFeasible
  rw [show (Finset.univ : Finset (Fin ([] : List (ℕ × ℕ)).length)) = ∅ from by decide]

/-- A lone continuation bit is a truncated instance encoding. -/
example : busOutDec [true] = false := by
  have h : bitDecode (α := BusOutInstance) [true] = none := rfl
  simp [busOutDec, h]

end MetaMathlibExt.Complexity.NPComplete.BusOut
