/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.RcpspTimeWindowsFeasibilityDefs
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

namespace MetaMathlibExt.Complexity.NPComplete.RcpspTimeWindowsFeasibility

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoded instance exactly when it is well formed and feasible. -/
private theorem dec_bitEncode (i : RcpspTimeWindowsFeasibilityInstance) :
    rcpspTimeWindowsFeasibilityDec (bitEncode i) = true ↔
      WellFormed i ∧ RcpspTimeWindowsFeasibilityFeasible i := by
  simp [rcpspTimeWindowsFeasibilityDec, bitDecode_bitEncode]

/-- Two unit activities that each need one unit of the one resource, capacity `1`, and the lags
`lags`. -/
private abbrev two (lags : List (ℕ × ℕ × ℕ × ℕ)) : RcpspTimeWindowsFeasibilityInstance :=
  ([(1, [1]), (1, [1])], [1], lags)

/-- Started at `0` and `1`, the activities never share a period. -/
private theorem staggered_usage (lags : List (ℕ × ℕ × ℕ × ℕ)) (t : ℕ) :
    ∑ j ∈ inProcess (two lags) ![0, 1] t, ((two lags).1.get j).2.getD 0 0 ≤ 1 := by
  change ∑ j ∈ inProcess (two []) ![0, 1] t, ((two []).1.get j).2.getD 0 0 ≤ 1
  rcases (show t = 0 ∨ t = 1 ∨ 2 ≤ t by omega) with rfl | rfl | ht
  · unfold inProcess; decide
  · unfold inProcess; decide
  · rw [show inProcess (two []) ![0, 1] t = ∅ from Finset.filter_false_of_mem fun j _ => by
      fin_cases j <;> simp <;> omega]
    simp

/-- The lag `S₁ - S₀ ≥ 1` is met by starting the activities at `0` and `1`. -/
private theorem one_after : RcpspTimeWindowsFeasibilityFeasible (two [(0, 1, 1, 0)]) := by
  refine ⟨![0, 1], ?_, fun k hk t => ?_⟩
  · simp only [List.mem_singleton]
    rintro l rfl a b ha hb
    have : a = 0 := Fin.ext ha
    have : b = 1 := Fin.ext hb
    subst_vars
    decide
  · have : k = 0 := by simpa using hk
    subst this
    exact staggered_usage _ t

/-- The lags `S₁ - S₀ ≥ 0` and `S₀ - S₁ ≥ 0` force a common start, which needs two units of the
resource. -/
private theorem together :
    ¬ RcpspTimeWindowsFeasibilityFeasible (two [(0, 1, 0, 0), (1, 0, 0, 0)]) := by
  rintro ⟨S, hlag, hres⟩
  have h1 := hlag (0, 1, 0, 0) (by simp) 0 1 rfl rfl
  have h2 := hlag (1, 0, 0, 0) (by simp) 1 0 rfl rfl
  have heq : S 1 = S 0 := by push_cast at h1 h2; omega
  have := hres 0 (by decide) (S 0)
  rw [show inProcess (two [(0, 1, 0, 0), (1, 0, 0, 0)]) S (S 0) = Finset.univ from
    Finset.filter_true_of_mem fun j _ => by fin_cases j <;> simp [heq]] at this
  exact absurd this (by decide)

/-- Opposite lags of `1` cannot both hold, even without resources. -/
example : ¬ RcpspTimeWindowsFeasibilityFeasible
    ([(1, []), (1, [])], [], [(0, 1, 1, 0), (1, 0, 1, 0)]) := by
  rintro ⟨S, hlag, -⟩
  have h1 := hlag (0, 1, 1, 0) (by simp) 0 1 rfl rfl
  have h2 := hlag (1, 0, 1, 0) (by simp) 1 0 rfl rfl
  push_cast at h1 h2
  omega

/-- The decision problem accepts the instance with the lag `S₁ - S₀ ≥ 1`. -/
example : rcpspTimeWindowsFeasibilityDec (bitEncode (two [(0, 1, 1, 0)])) = true :=
  (dec_bitEncode _).2 ⟨by unfold WellFormed; decide, one_after⟩

/-- It rejects the well-formed instance that forces a common start. -/
example : WellFormed (two [(0, 1, 0, 0), (1, 0, 0, 0)]) ∧
    rcpspTimeWindowsFeasibilityDec (bitEncode (two [(0, 1, 0, 0), (1, 0, 0, 0)])) = false := by
  refine ⟨by unfold WellFormed; decide, ?_⟩
  simp [rcpspTimeWindowsFeasibilityDec, bitDecode_bitEncode, together]

/-- Malformed: a lag naming the missing activity `5`, which constrains nothing. -/
example : RcpspTimeWindowsFeasibilityFeasible (two [(0, 5, 9, 0)]) ∧
    ¬ WellFormed (two [(0, 5, 9, 0)]) := by
  refine ⟨⟨![0, 1], fun l hl a b _ hb => ?_, fun k hk t => ?_⟩, by unfold WellFormed; decide⟩
  · simp only [List.mem_singleton] at hl
    subst hl
    have := b.isLt
    change (b : ℕ) = 5 at hb
    change _ < 2 at this
    omega
  · have : k = 0 := by simpa using hk
    subst this
    exact staggered_usage _ t

/-- Malformed: an activity listing no requirement for the one resource. -/
example : ¬ WellFormed (([(1, [])], [1], []) : RcpspTimeWindowsFeasibilityInstance) := by
  unfold WellFormed; decide

/-- A lone continuation bit is a truncated instance encoding. -/
example : rcpspTimeWindowsFeasibilityDec [true] = false := by
  have h : bitDecode (α := RcpspTimeWindowsFeasibilityInstance) [true] = none := rfl
  simp [rcpspTimeWindowsFeasibilityDec, h]

end MetaMathlibExt.Complexity.NPComplete.RcpspTimeWindowsFeasibility
