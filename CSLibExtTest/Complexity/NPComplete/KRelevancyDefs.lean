/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.KRelevancyDefs
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

namespace MetaMathlibExt.Complexity.NPComplete.KRelevancy

open MetaMathlibExt.Complexity.NPComplete.IntegerProgramming (toInt)
open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoding exactly when the instance is well formed and
feasible. -/
example (i : KRelevancyInstance) :
    kRelevancyDec (bitEncode i) = true ↔ WellFormed i ∧ KRelevancyFeasible i := by
  simp [kRelevancyDec, bitDecode_bitEncode]

/-- One variable, the given constraints `x · y ≤ b`, and the bound `1`. -/
private abbrev oneVar (X : List (List (ℕ × ℕ) × (ℕ × ℕ))) : KRelevancyInstance := (1, X, 1)

/-- `y ≤ 1`. -/
private abbrev le1 : List (ℕ × ℕ) × (ℕ × ℕ) := ([(1, 0)], (1, 0))

/-- `-y ≤ 1`. -/
private abbrev ge1 : List (ℕ × ℕ) × (ℕ × ℕ) := ([(0, 1)], (1, 0))

/-- A constraint of one variable reads as `toInt x₀ * y₀ ≤ toInt b`. -/
private theorem satisfies_one (xb : List (ℕ × ℕ) × (ℕ × ℕ)) (y : Fin 1 → ℚ) :
    Satisfies xb y ↔ (toInt (xb.1.getD 0 (0, 0)) : ℚ) * y 0 ≤ toInt xb.2 := by
  simp [Satisfies]

/-- The single constraint `y ≤ 1` is relevant to itself. -/
private theorem one_feasible : KRelevancyFeasible (oneVar [le1]) :=
  ⟨Finset.univ, by decide, fun _ h k => h k (Finset.mem_univ _)⟩

/-- Neither of `y ≤ 1` and `-y ≤ 1` implies the other, so one constraint does not suffice:
`y = -2` meets only the first, `y = 2` only the second. -/
private theorem two_infeasible : ¬ KRelevancyFeasible (oneVar [le1, ge1]) := by
  rintro ⟨S, hS, h⟩
  change S.card ≤ 1 at hS
  have hk : ∀ k : Fin (oneVar [le1, ge1]).2.1.length, k = 0 ∨ k = 1 := by decide
  have h01 : ¬ ((0 : Fin (oneVar [le1, ge1]).2.1.length) ∈ S ∧
      (1 : Fin (oneVar [le1, ge1]).2.1.length) ∈ S) := by
    rintro ⟨h0, h1⟩
    have h2 : ({0, 1} : Finset (Fin (oneVar [le1, ge1]).2.1.length)).card = 2 := by decide
    have := Finset.card_le_card
      (show ({0, 1} : Finset (Fin (oneVar [le1, ge1]).2.1.length)) ⊆ S by
        intro k hk'
        simp only [Finset.mem_insert, Finset.mem_singleton] at hk'
        rcases hk' with rfl | rfl <;> assumption)
    omega
  by_cases h0 : (0 : Fin (oneVar [le1, ge1]).2.1.length) ∈ S
  · have h1 : (1 : Fin (oneVar [le1, ge1]).2.1.length) ∉ S := fun h1 => h01 ⟨h0, h1⟩
    have := h (fun _ => -2) (fun k hk' => by
      rcases hk k with rfl | rfl
      · rw [satisfies_one]; norm_num [toInt]
      · exact absurd hk' h1) 1
    rw [satisfies_one] at this
    norm_num [toInt] at this
  · have := h (fun _ => 2) (fun k hk' => by
      rcases hk k with rfl | rfl
      · exact absurd hk' h0
      · rw [satisfies_one]; norm_num [toInt]) 0
    rw [satisfies_one] at this
    norm_num [toInt] at this

/-- The decision problem accepts the encoding of `oneVar [le1]`. -/
example : kRelevancyDec (bitEncode (oneVar [le1])) = true := by
  have hw : WellFormed (oneVar [le1]) := by unfold WellFormed; decide
  simp [kRelevancyDec, bitDecode_bitEncode, hw, one_feasible]

/-- It rejects the encoding of the well-formed instance `oneVar [le1, ge1]`. -/
example : WellFormed (oneVar [le1, ge1]) ∧
    kRelevancyDec (bitEncode (oneVar [le1, ge1])) = false := by
  refine ⟨by unfold WellFormed; decide, ?_⟩
  simp [kRelevancyDec, bitDecode_bitEncode, two_infeasible]

/-- Malformed: `([(2, 1)], (1, 0))` decodes to `y ≤ 1` again (`2 - 1 = 1`), so the constraints are
not distinct. One of the two copies implies the other, so the feasibility predicate alone accepts
the instance. -/
example : KRelevancyFeasible (oneVar [le1, ([(2, 1)], (1, 0))]) ∧
    ¬ WellFormed (oneVar [le1, ([(2, 1)], (1, 0))]) ∧
    kRelevancyDec (bitEncode (oneVar [le1, ([(2, 1)], (1, 0))])) = false := by
  have hw : ¬ WellFormed (oneVar [le1, ([(2, 1)], (1, 0))]) := by unfold WellFormed; decide
  refine ⟨⟨{0}, by decide, fun y h k => ?_⟩, hw, ?_⟩
  · have h0 := h 0 (Finset.mem_singleton_self _)
    rw [satisfies_one] at h0 ⊢
    fin_cases k <;> simpa [toInt] using h0
  · simp [kRelevancyDec, bitDecode_bitEncode, hw]

/-- Malformed: the bound `K = 2` exceeds `|X| = 1`. -/
example : ¬ WellFormed ((1, [le1], 2) : KRelevancyInstance) := by unfold WellFormed; decide

/-- Malformed: a constraint tuple of length `2` with `m = 1`. -/
example : ¬ WellFormed ((1, [([(1, 0), (1, 0)], (1, 0))], 1) : KRelevancyInstance) := by
  unfold WellFormed; decide

/-- A lone continuation bit is a truncated instance encoding. -/
example : kRelevancyDec [true] = false := by
  have h : bitDecode (α := KRelevancyInstance) [true] = none := rfl
  simp [kRelevancyDec, h]

end MetaMathlibExt.Complexity.NPComplete.KRelevancy
