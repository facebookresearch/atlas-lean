/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.TwoDimensionalBandwidthDefs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

namespace MetaMathlibExt.Complexity.NPComplete.TwoDimensionalBandwidth

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open Bandwidth (BandwidthInstance)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : BandwidthInstance) :
    twoDimensionalBandwidthDec (bitEncode i) = true ↔
      Bandwidth.WellFormed i ∧ TwoDimensionalBandwidthFeasible i := by
  simp [twoDimensionalBandwidthDec, bitDecode_bitEncode]

/-- Two vertices joined by an edge, with bound `K`. -/
private abbrev edge (K : ℕ) : BandwidthInstance := (2, [(0, 1)], K)

/-- The two vertices of the edge are adjacent. -/
private theorem edge_adj (K : ℕ) :
    (Cslib.Complexity.Karp.edgeGraph (edge K).1 (edge K).2.1).Adj 0 1 := by
  simp [Cslib.Complexity.Karp.edgeGraph]

/-- Placing the ends of the edge at `(0, 0)` and `(1, 0)` puts them at `ℓ¹` distance `1`; the
decision problem accepts the edge with bound `1`. -/
example : twoDimensionalBandwidthDec (bitEncode (edge 1)) = true := by
  have hw : Bandwidth.WellFormed (edge 1) := by unfold Bandwidth.WellFormed; decide
  have hf : TwoDimensionalBandwidthFeasible (edge 1) := by
    refine ⟨fun v => ![(v : ℤ), 0], ?_, fun u v h => ?_⟩
    · intro a b hab
      have := congrFun hab 0
      simp at this
      exact Fin.ext (by exact_mod_cast this)
    · fin_cases u <;> fin_cases v <;> simp_all [Cslib.Complexity.Karp.edgeGraph, Fin.sum_univ_two]
  simp [twoDimensionalBandwidthDec, bitDecode_bitEncode, hw, hf]

/-- With bound `0` the ends of the edge would share a lattice point, which the injectivity of
the placement forbids. -/
private theorem edge_zero_infeasible : ¬ TwoDimensionalBandwidthFeasible (edge 0) := by
  rintro ⟨f, hf, h⟩
  have hd : ∑ j, (f 0 j - f 1 j).natAbs ≤ 0 := h 0 1 (edge_adj 0)
  rw [Fin.sum_univ_two] at hd
  have h0 : f 0 = f 1 := by
    funext j
    fin_cases j <;> simp <;> omega
  exact absurd (hf h0) (by decide)

/-- The decision problem rejects the well-formed edge with bound `0`. -/
example : Bandwidth.WellFormed (edge 0) ∧ twoDimensionalBandwidthDec (bitEncode (edge 0)) = false :=
  ⟨by unfold Bandwidth.WellFormed; decide,
    by simp [twoDimensionalBandwidthDec, bitDecode_bitEncode, edge_zero_infeasible]⟩

/-- Malformed: a self-loop. The graph drops it, so any placement of the single vertex works and
the feasibility predicate accepts the instance with bound `0`; the decision problem rejects it. -/
example : TwoDimensionalBandwidthFeasible ((1, [(0, 0)], 0) : BandwidthInstance) ∧
    twoDimensionalBandwidthDec (bitEncode ((1, [(0, 0)], 0) : BandwidthInstance)) = false := by
  have hw : ¬ Bandwidth.WellFormed ((1, [(0, 0)], 0) : BandwidthInstance) := by
    unfold Bandwidth.WellFormed; decide
  refine ⟨⟨fun _ => 0, fun a b _ => Subsingleton.elim a b, fun u v h => ?_⟩,
    by simp [twoDimensionalBandwidthDec, bitDecode_bitEncode, hw]⟩
  exact absurd (Subsingleton.elim u v) h.ne

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : twoDimensionalBandwidthDec [true] = false := by
  have h : bitDecode (α := BandwidthInstance) [true] = none := rfl
  simp [twoDimensionalBandwidthDec, h]

end MetaMathlibExt.Complexity.NPComplete.TwoDimensionalBandwidth
