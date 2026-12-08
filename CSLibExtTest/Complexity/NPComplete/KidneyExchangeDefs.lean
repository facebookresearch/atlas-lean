/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.KidneyExchangeDefs
import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.Tactic.FinCases

namespace MetaMathlibExt.Complexity.NPComplete.KidneyExchange

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- Two patients donating to each other, with cycle bound `L`. -/
private abbrev pair (L : ℕ) : KidneyExchangeInstance := (2, [(0, 1), (1, 0)], L)

/-- The four-cycle `0 → 1 → 2 → 3 → 0` with cycle bound `3`. -/
private abbrev square : KidneyExchangeInstance := (4, [(0, 1), (1, 2), (2, 3), (3, 0)], 3)

/-- The decision problem accepts exactly the encodings of well-formed feasible instances. -/
example (i : KidneyExchangeInstance) :
    kidneyExchangeDec (bitEncode i) = true ↔ WellFormed i ∧ KidneyExchangeFeasible i := by
  simp [kidneyExchangeDec, bitDecode_bitEncode]

/-- Swapping the two patients is a cover by one cycle of length `2`, within any bound `L ≥ 2`. -/
private theorem pair_feasible (L : ℕ) (hL : 2 ≤ L) : KidneyExchangeFeasible (pair L) := by
  refine ⟨Equiv.swap 0 1, fun v => ⟨?_, ?_⟩⟩
  · fin_cases v <;> simp [Graph]
  · refine le_trans (Function.IsPeriodicPt.minimalPeriod_le (by decide) ?_) hL
    fin_cases v <;> rfl

/-- The decision problem accepts the two-cycle with bound `3`. -/
example : kidneyExchangeDec (bitEncode (pair 3)) = true := by
  have hw : WellFormed (pair 3) := by unfold WellFormed; decide
  simp [kidneyExchangeDec, bitDecode_bitEncode, hw, pair_feasible 3 (by decide)]

/-- A patient whose pair donates to no one cannot be covered. -/
private theorem dead_end_infeasible :
    ¬ KidneyExchangeFeasible ((2, [(0, 1)], 3) : KidneyExchangeInstance) := by
  rintro ⟨σ, h⟩
  have := (h 1).1
  simp [Graph] at this

/-- The decision problem rejects the well-formed instance with a dead end. -/
example : WellFormed ((2, [(0, 1)], 3) : KidneyExchangeInstance) ∧
    kidneyExchangeDec (bitEncode ((2, [(0, 1)], 3) : KidneyExchangeInstance)) = false := by
  refine ⟨by unfold WellFormed; decide, ?_⟩
  simp [kidneyExchangeDec, bitDecode_bitEncode, dead_end_infeasible]

/-- The only cover of the four-cycle is the four-cycle itself, longer than the bound `3`. -/
private theorem square_infeasible : ¬ KidneyExchangeFeasible square := by
  rintro ⟨σ, h⟩
  have next : ∀ v : Fin 4, σ v = v + 1 := by
    intro v
    have hv := (h v).1
    simp only [Graph, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hv
    apply Fin.ext
    fin_cases v <;> simp at hv ⊢ <;> omega
  have iter : ∀ k : ℕ, (((⇑σ)^[k] 0 : Fin 4) : ℕ) = k % 4 := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', next, Fin.val_add, ih]
      simp only [Fin.val_one]
      omega
  have hper : Function.IsPeriodicPt σ 4 0 := Fin.ext (iter 4)
  have hpos := hper.minimalPeriod_pos (by decide)
  have hle := (h 0).2
  have hfix := congrArg Fin.val (Function.isPeriodicPt_minimalPeriod σ 0)
  change (((⇑σ)^[Function.minimalPeriod σ 0] 0 : Fin 4) : ℕ) = 0 at hfix
  rw [iter] at hfix
  change Function.minimalPeriod σ 0 ≤ 3 at hle
  omega

/-- The decision problem rejects the well-formed four-cycle with bound `3`. -/
example : WellFormed square ∧ kidneyExchangeDec (bitEncode square) = false := by
  refine ⟨by unfold WellFormed; decide, ?_⟩
  simp [kidneyExchangeDec, bitDecode_bitEncode, square_infeasible]

/-- A self-donation arc lets the identity cover one patient, so feasibility alone holds. -/
private theorem loop_feasible :
    KidneyExchangeFeasible ((1, [(0, 0)], 3) : KidneyExchangeInstance) :=
  ⟨Equiv.refl _, fun v => ⟨by fin_cases v; simp [Graph], by simp⟩⟩

/-- Well-formedness forbids self-donation, and so does the decision problem. -/
example : ¬ WellFormed ((1, [(0, 0)], 3) : KidneyExchangeInstance) ∧
    kidneyExchangeDec (bitEncode ((1, [(0, 0)], 3) : KidneyExchangeInstance)) = false := by
  have hw : ¬ WellFormed ((1, [(0, 0)], 3) : KidneyExchangeInstance) := by
    unfold WellFormed; decide
  exact ⟨hw, by simp [kidneyExchangeDec, bitDecode_bitEncode, hw]⟩

/-- Cycle bounds below `3` are malformed, even where a cover within the bound exists. -/
example : ¬ WellFormed (pair 2) ∧ KidneyExchangeFeasible (pair 2) :=
  ⟨by unfold WellFormed; decide, pair_feasible 2 le_rfl⟩

/-- Malformed: a repeated arc, and an endpoint out of range. -/
example : ¬ WellFormed ((2, [(0, 1), (0, 1)], 3) : KidneyExchangeInstance) ∧
    ¬ WellFormed ((2, [(0, 2)], 3) : KidneyExchangeInstance) := by
  constructor <;> (unfold WellFormed; decide)

/-- A lone continuation bit is a truncated instance encoding. -/
example : kidneyExchangeDec [true] = false := by
  have h : bitDecode (α := KidneyExchangeInstance) [true] = none := rfl
  simp [kidneyExchangeDec, h]

end MetaMathlibExt.Complexity.NPComplete.KidneyExchange
