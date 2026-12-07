/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.CostParametricLinearProgrammingFixedQDefs
import Mathlib.Tactic.Linarith

namespace MetaMathlibExt.Complexity.NPComplete.CostParametricLinearProgrammingFixedQ

open MetaMathlibExt.Complexity.NPComplete.CostParametricLinearProgramming
  (CostParametricLinearProgrammingInstance qVal CostParametricLinearProgrammingFeasible coords
    threshold)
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
example (q : ℚ) (i : CostParametricLinearProgrammingInstance) :
    costParametricLinearProgrammingFixedQDec q (bitEncode i) = true ↔
      WellFormed q i ∧ CostParametricLinearProgrammingFeasible i := by
  simp [costParametricLinearProgrammingFixedQDec, bitDecode_bitEncode]

/-- The coordinate set of `cov` is everything. -/
private theorem coords_cov : coords cov = Finset.univ := by decide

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

/-- With `q = 1` the decision problem accepts the constraint `y ≥ 1`. -/
example : costParametricLinearProgrammingFixedQDec 1 (bitEncode cov) = true := by
  have hw : WellFormed 1 cov :=
    ⟨by unfold CostParametricLinearProgramming.WellFormed; decide, by norm_num [qVal]⟩
  simp [costParametricLinearProgrammingFixedQDec, bitDecode_bitEncode, hw,
    covL_feasible _ coords_cov]

/-- With `q = 1` the decision problem rejects the well-formed unconstrained instance. -/
example : WellFormed 1 free ∧ costParametricLinearProgrammingFixedQDec 1 (bitEncode free) =
    false := by
  refine ⟨⟨by unfold CostParametricLinearProgramming.WellFormed; decide, by norm_num [qVal]⟩, ?_⟩
  simp [costParametricLinearProgrammingFixedQDec, bitDecode_bitEncode, free_infeasible]

/-- The parent accepts `cov`, whose `q` is `1`, but the restriction to `q = 2` rejects it. -/
example : CostParametricLinearProgramming.WellFormed cov ∧
    CostParametricLinearProgrammingFeasible cov ∧ ¬ WellFormed 2 cov ∧
    costParametricLinearProgrammingFixedQDec 2 (bitEncode cov) = false := by
  have hw : ¬ WellFormed 2 cov := fun h => absurd h.2 (by norm_num [qVal])
  exact ⟨by unfold CostParametricLinearProgramming.WellFormed; decide, covL_feasible _ coords_cov,
    hw, by simp [costParametricLinearProgrammingFixedQDec, bitDecode_bitEncode, hw]⟩

/-- A zero denominator reads `q` as `0`, but the parent's well-formedness still rejects it. -/
example : qVal ((1, [], [0], (1, 0)) : CostParametricLinearProgrammingInstance) = 0 ∧
    ¬ WellFormed 0 ((1, [], [0], (1, 0)) : CostParametricLinearProgrammingInstance) :=
  ⟨by norm_num [qVal],
    fun h => absurd h.1 (by unfold CostParametricLinearProgramming.WellFormed; decide)⟩

/-- A lone continuation bit is a truncated instance encoding. -/
example (q : ℚ) : costParametricLinearProgrammingFixedQDec q [true] = false := by
  have h : bitDecode (α := CostParametricLinearProgrammingInstance) [true] = none := rfl
  simp [costParametricLinearProgrammingFixedQDec, h]

end MetaMathlibExt.Complexity.NPComplete.CostParametricLinearProgrammingFixedQ
