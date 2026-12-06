/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.CostParametricLinearProgrammingDefs
import Mathlib.Tactic.Linarith

namespace MetaMathlibExt.Complexity.NPComplete.CostParametricLinearProgramming

open MetaMathlibExt.Complexity.NPComplete.IntegerProgramming (toInt)
open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- One coordinate, the constraint `y ≥ 1`, coordinate list `L`, `q = 1`. -/
private abbrev covL (L : List ℕ) : CostParametricLinearProgrammingInstance :=
  (1, [([(1, 0)], (1, 0))], L, (1, 1))

/-- The constraint `y ≥ 1` with coordinate set `{0}`. -/
private abbrev cov : CostParametricLinearProgrammingInstance := covL [0]

/-- One coordinate, no constraint, coordinate set `{0}`, `q = 1`. -/
private abbrev free : CostParametricLinearProgrammingInstance := (1, [], [0], (1, 1))

/-- The decision problem accepts exactly the encodings of well-formed feasible instances. -/
example (i : CostParametricLinearProgrammingInstance) :
    costParametricLinearProgrammingDec (bitEncode i) = true ↔
      WellFormed i ∧ CostParametricLinearProgrammingFeasible i := by
  simp [costParametricLinearProgrammingDec, bitDecode_bitEncode]

/-- `q` is the fraction `(numerator, denominator)`; a zero denominator reads as `0`. -/
example : qVal cov = 1 ∧ qVal (1, [], [0], (3, 2)) = 3 / 2 ∧ qVal (1, [], [0], (1, 0)) = 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> norm_num [qVal]

/-- The coordinate set of `cov` is everything. -/
private theorem coords_cov : coords cov = Finset.univ := by decide

/-- A coordinate list naming `1` out of range gives the same coordinate set. -/
private theorem coords_cov01 : coords (covL [0, 1]) = Finset.univ := by decide

/-- The coordinate set of `free` is everything. -/
private theorem coords_free : coords free = Finset.univ := by decide

/-- With cost `1` the minimum over `y ≥ 1` is `1`, above the threshold `1 / 2`. -/
private theorem covL_feasible (L : List ℕ) (hL : coords (covL L) = Finset.univ) :
    CostParametricLinearProgrammingFeasible (covL L) := by
  refine ⟨fun _ => 1, by simp [qVal], 1, ⟨⟨fun _ => 1, ⟨fun _ => zero_le_one, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · intro xb hxb
    simp only [List.mem_singleton] at hxb
    subst hxb
    simp [toInt]
  · simp [hL]
  · rintro _ ⟨y, ⟨-, hrow⟩, rfl⟩
    have := hrow _ (List.mem_singleton_self _)
    simp [toInt] at this
    simpa [hL] using this
  · simp [threshold, hL]
    norm_num

/-- The decision problem accepts the constraint `y ≥ 1`. -/
example : costParametricLinearProgrammingDec (bitEncode cov) = true := by
  have hw : WellFormed cov := by unfold WellFormed; decide
  simp [costParametricLinearProgrammingDec, bitDecode_bitEncode, hw, covL_feasible _ coords_cov]

/-- Without constraints a minimum exists only for a cost `c ≥ 0`, and then it is `0`, never above
the threshold `c / 2`. -/
private theorem free_infeasible : ¬ CostParametricLinearProgrammingFeasible free := by
  rintro ⟨c, -, μ, ⟨⟨y, ⟨hy, -⟩, hμ⟩, hlow⟩, hth⟩
  have h0 : μ ≤ 0 := hlow ⟨fun _ => 0, ⟨fun _ => le_rfl, by simp⟩, by simp⟩
  have h1 : μ ≤ ∑ j ∈ coords free, c j * (y j + 1) :=
    hlow ⟨fun j => y j + 1, ⟨fun j => by linarith [hy j], by simp⟩, rfl⟩
  simp [coords_free] at hμ h1
  simp [threshold, coords_free] at hth
  have hy0 := hy 0
  have hc : 0 ≤ c 0 := by nlinarith
  rw [abs_of_nonneg hc, min_eq_left hc] at hth
  linarith

/-- The decision problem rejects the well-formed unconstrained instance. -/
example : WellFormed free ∧ costParametricLinearProgrammingDec (bitEncode free) = false := by
  refine ⟨by unfold WellFormed; decide, ?_⟩
  simp [costParametricLinearProgrammingDec, bitDecode_bitEncode, free_infeasible]

/-- A coordinate out of range is ignored by feasibility, which still holds; well-formedness
rejects it, and so does the decision problem. -/
example : CostParametricLinearProgrammingFeasible (covL [0, 1]) ∧ ¬ WellFormed (covL [0, 1]) ∧
    costParametricLinearProgrammingDec (bitEncode (covL [0, 1])) = false := by
  have hw : ¬ WellFormed (covL [0, 1]) := by unfold WellFormed; decide
  exact ⟨covL_feasible _ coords_cov01, hw,
    by simp [costParametricLinearProgrammingDec, bitDecode_bitEncode, hw]⟩

/-- Malformed: no coordinates, a row of the wrong length, and denominator `0`. -/
example : ¬ WellFormed ((1, [], [], (1, 1)) : CostParametricLinearProgrammingInstance) ∧
    ¬ WellFormed ((1, [([], (1, 0))], [0], (1, 1)) : CostParametricLinearProgrammingInstance) ∧
    ¬ WellFormed ((1, [], [0], (1, 0)) : CostParametricLinearProgrammingInstance) := by
  refine ⟨?_, ?_, ?_⟩ <;> (unfold WellFormed; decide)

/-- A lone continuation bit is a truncated instance encoding. -/
example : costParametricLinearProgrammingDec [true] = false := by
  have h : bitDecode (α := CostParametricLinearProgrammingInstance) [true] = none := rfl
  simp [costParametricLinearProgrammingDec, h]

end MetaMathlibExt.Complexity.NPComplete.CostParametricLinearProgramming
