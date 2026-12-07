/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Complexity.Karp.SubsetSumDynamicProgramming
meta import CSLibExt.Computability.Complexity.Karp.SubsetSumDynamicProgramming
import CSLibExt.Computability.Complexity.Consequences
import Mathlib.Data.List.Sublists

/-! # Binary SUBSET-SUM: recognition, certificates, and malformed inputs -/

open Cslib.Complexity.Karp

-- Execute the real parser and dynamic program as well as checking its mathematical specification.
#eval show IO Unit from do
  let answers := [subsetSumDP (encodeSS [2, 3, 8, 11] 13), subsetSumDP (encodeSS [2, 3, 8, 11] 7),
    subsetSumDP [], subsetSumDP (encodeSS [3, 3] 6)]
  unless answers == [true, false, false, true] do
    throw (IO.userError s!"unexpected subset-sum answers: {answers}")

-- Independent finite oracle for the small fixtures, not the implementation of the DP.
private theorem eq_enumeration (xs : List ℕ) (t : ℕ) :
    subsetSumDP (encodeSS xs t) = decide (t ∈ xs.sublists.map List.sum) := by
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq, subsetSumDP_encodeSS, List.mem_map, List.mem_sublists]

-- Selecting both positions is distinct from selecting a single item twice.
example : subsetSumDP (encodeSS [3, 3] 6) = true := by rw [eq_enumeration]; decide
example : subsetSumDP (encodeSS [3] 6) = false := by rw [eq_enumeration]; decide
example : SSVerify.ssCheck (encodeSS [3, 3] 6) [true, true] = true := by decide +kernel
example : SSVerify.ssCheck (encodeSS [3, 3] 6) [false, true] = false := by decide +kernel

-- Empty selection can certify zero even when zero-valued items are present.
example : subsetSumDP (encodeSS [] 0) = true := by rw [eq_enumeration]; decide
example : subsetSumDP (encodeSS [0, 4] 0) = true := by rw [eq_enumeration]; decide

-- No target frame is not the same word as the encoded empty, zero-target instance.
example : SSVerify.decodeSS [] = none ∧ subsetSumDP [] = false := by decide +kernel
-- One unpaired marker after the target is a truncated item, not an absent item.
example : subsetSumDP (encodeSS [] 0 ++ [true]) = false := by decide +kernel
-- A zero bit as a numeral payload is noncanonical: the canonical encoding of zero is empty.
example : subsetSumDP [true, false, false] = false := by decide +kernel

-- The canonical class consequence uses a machine for the language, not the DP's tick count.
example (h : subsetSumDP ∈ MetaMathlibExt.ComplexityTheory.P) :
    MetaMathlibExt.ComplexityTheory.P = MetaMathlibExt.ComplexityTheory.NP :=
  Cslib.Complexity.NPComplete.P_eq_NP subsetSumDP_npComplete h
example : subsetSumDP (encodeSS [2, 3, 8, 11] 13) = true := by rw [eq_enumeration]; decide
example : subsetSumDP (encodeSS [2, 3, 8, 11] 7) = false := by rw [eq_enumeration]; decide
