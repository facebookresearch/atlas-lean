/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.QuotientCutDefs
import Mathlib.Tactic.IntervalCases

namespace MetaMathlibExt.Complexity.NPComplete.QuotientCut

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : QuotientCutInstance) :
    quotientCutDec (bitEncode i) = true ↔ WellFormed i ∧ QuotientCutFeasible i := by
  simp [quotientCutDec, bitDecode_bitEncode]

/-- Two vertices of weight `1` joined by an edge of cost `c`, with bound `K`. -/
private abbrev pair (c K : ℕ) : QuotientCutInstance := (2, [1, 1], [(0, 1, c)], K)

/-- Two isolated vertices of weight `1`, with bound `K`. -/
private abbrev twoIsolated (K : ℕ) : QuotientCutInstance := (2, [1, 1], [], K)

/-- The balance of the underlying `b`-balanced-cut instance is fixed at `1/2`. -/
example : toBBalancedCut (pair 3 1) = (2, [1, 1], [(0, 1, 3)], (1, 2), 1) := rfl

/-- The cut `{0}` has two non-empty sides and quotient `1 / min(1, 1) = 1`. -/
private theorem pair_feasible : QuotientCutFeasible (pair 1 1) :=
  ⟨{0}, by decide, by decide, by decide⟩

/-- The decision problem accepts the pair with edge cost `1` and bound `1`. -/
example : quotientCutDec (bitEncode (pair 1 1)) = true := by
  have hw : WellFormed (pair 1 1) := by unfold WellFormed BBalancedCut.WellFormed; decide
  simp [quotientCutDec, bitDecode_bitEncode, hw, pair_feasible]

set_option synthInstance.maxSize 1024 in
/-- A cut with two non-empty sides separates the two vertices and has quotient `2 > 1`. -/
private theorem pair_infeasible : ¬ QuotientCutFeasible (pair 2 1) := by
  rintro ⟨C, hC, hpos, hcut⟩
  have hsub : C ∈ ({0, 1} : Finset ℕ).powerset := Finset.mem_powerset.2 fun v hv => by
    have : v < 2 := hC v hv
    interval_cases v <;> simp
  have key : ∀ C ∈ ({0, 1} : Finset ℕ).powerset,
      ¬ (0 < min (BBalancedCut.weight (toBBalancedCut (pair 2 1)) C)
          (BBalancedCut.weight (toBBalancedCut (pair 2 1)) (Finset.range 2 \ C)) ∧
        BBalancedCut.cutCost (toBBalancedCut (pair 2 1)) C ≤
          1 * min (BBalancedCut.weight (toBBalancedCut (pair 2 1)) C)
            (BBalancedCut.weight (toBBalancedCut (pair 2 1)) (Finset.range 2 \ C))) := by
    decide
  exact key C hsub ⟨hpos, hcut⟩

/-- The decision problem rejects the well-formed pair with edge cost `2` and bound `1`. -/
example : WellFormed (pair 2 1) ∧ quotientCutDec (bitEncode (pair 2 1)) = false :=
  ⟨by unfold WellFormed BBalancedCut.WellFormed; decide,
    by simp [quotientCutDec, bitDecode_bitEncode, pair_infeasible]⟩

/-- The empty cut is excluded: one side weighs `0`, so the minimum is not positive, although its
cost `0` would meet any bound. -/
example : ¬ 0 < min (BBalancedCut.weight (toBBalancedCut (pair 2 1)) ∅)
    (BBalancedCut.weight (toBBalancedCut (pair 2 1)) (Finset.range 2 \ ∅)) := by
  decide

/-- Malformed: the bound `0`. Two isolated vertices have a cut of cost `0`, so the feasibility
predicate accepts the instance; the clause `0 < K` rejects it. -/
example : QuotientCutFeasible (twoIsolated 0) ∧
    quotientCutDec (bitEncode (twoIsolated 0)) = false := by
  have hw : ¬ WellFormed (twoIsolated 0) := by unfold WellFormed BBalancedCut.WellFormed; decide
  exact ⟨⟨{0}, by decide, by decide, by decide⟩, by simp [quotientCutDec, bitDecode_bitEncode, hw]⟩

/-- Malformed: one weight missing, and an edge listed in both orientations. -/
example : ¬ WellFormed ((2, [1], [(0, 1, 1)], 1) : QuotientCutInstance) ∧
    ¬ WellFormed ((2, [1, 1], [(0, 1, 1), (1, 0, 1)], 1) : QuotientCutInstance) := by
  constructor <;> (unfold WellFormed BBalancedCut.WellFormed; decide)

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : quotientCutDec [true] = false := by
  have h : bitDecode (α := QuotientCutInstance) [true] = none := rfl
  simp [quotientCutDec, h]

end MetaMathlibExt.Complexity.NPComplete.QuotientCut
