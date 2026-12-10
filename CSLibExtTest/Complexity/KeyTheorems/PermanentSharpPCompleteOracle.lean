/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.KeyTheorems.PermanentSharpPComplete.Oracle.Answer
import CSLibExt.Complexity.KeyTheorems.PermanentSharpPComplete.Oracle.Reverse
import CSLibExt.Complexity.KeyTheorems.PermanentSharpPComplete.Oracle.Slice
import CSLibExt.Complexity.KeyTheorems.PermanentSharpPComplete.Oracle.Stats
import CSLibExt.Complexity.KeyTheorems.PermanentSharpPComplete.Oracle.Transport
import Mathlib.Tactic.NormNum

/-!
# Tests for the oracle plumbing of the permanent's `#P`-hardness

Small evaluations of the raw scans on concrete bit lists, including inputs outside the intended
shapes, and the polynomial-time statements at their intended types.
-/

@[expose] public section

open MetaMathlibExt.BitstringEncoding MetaMathlibExt.ComplexityTheory
open MetaMathlibExt.Complexity.KeyTheorems.PermanentSharpPComplete
open MetaMathlibExt.Complexity.KeyTheorems.PermanentSharpPComplete.Oracle
open Cslib.Complexity.DenseSAT

namespace PermanentSharpPCompleteOracleTest

/-! ### Polynomial-time statements -/

example : IsPolyTime (Prod.fst : List Bool × List (List Bool × ℕ) → List Bool) :=
  isPolyTime_historyInput

example : IsPolyTime (fun p : List Bool × List (List Bool × ℕ) =>
    (p.1, Computability.encodeNat (firstAns p.2))) := isPolyTime_firstAns

example : IsPolyTime stats := isPolyTime_stats

example : IsPolyTime slice := isPolyTime_slice

example : IsPolyTime (List.reverse : List Bool → List Bool) := isPolyTime_reverse

/-! ### First answer -/

example : firstAns [] = 0 := rfl

example : firstAns [([true], 5), ([false], 7)] = 5 := rfl

-- The raw machine keeps the framed input and re-encodes the binary code found after the framed
-- query of the first pair (here `6`, least significant bit first `0 1 1`).
example : ansRaw (delimit (bitEncode [true, false]) ++
      delimit (delimit (bitEncode [true]) ++ [false, true, true]) ++
      delimit (delimit (bitEncode [false]) ++ [true])) =
    delimit (bitEncode [true, false]) ++ bitEncode [false, true, true] := by decide

-- No pair: the answer is `0`, whose binary code is empty.
example : ansRaw (delimit (bitEncode [true])) = delimit (bitEncode [true]) := by decide

/-! ### Statistics of a formula -/

-- Two clauses of three slots with three literal slots in all.
example : stats (encodeCNF [[some true, none, some false], [none, some true, none]]) =
    List.replicate 6 true ++ false :: List.replicate 4 true := by decide

-- The first clause alone determines the unary length, even when later clauses differ.
example : stats (encodeCNF [[none], [some true, some true, some false]]) =
    List.replicate 6 true ++ false :: List.replicate 2 true := by decide

example : stats (encodeCNF [[some false, some true]]) ≠
    List.replicate 4 true ++ false :: List.replicate 2 true := by decide

example (φ : CNF) (hφ : φ ≠ []) (h : ∀ c ∈ φ, c.length = 3) :
    stats (encodeCNF φ) =
      List.replicate (2 * numLits φ) true ++ false :: List.replicate 4 true :=
  stats_encodeCNF φ 3 hφ h

/-! ### Windows of binary numbers -/

-- Mask `1 1 0 1 1`: drop two bits, keep two.
example : sliceBits ([true, true, false, true, true], [true, false, true, true, true]) =
    [true, true] := by decide

-- A short code keeps only the bits it has.
example : sliceBits ([true, true, false, true, true], [true, false, true]) = [true] := by decide

example : sliceBits ([true, true, false, true, true], [true]) = [] := by decide

example : slice ([true, true, false, true, true], [true, false, true, true]) = 3 := by decide

example : slice ([true, true, false, true, true], [true, false, false, true, true]) ≠ 3 := by
  decide

example : slice (List.replicate (2 * 1) true ++ false :: List.replicate 2 true,
    Computability.encodeNat 13) = 3 :=
  (slice_mask 1 2 13).trans (by norm_num)

example : (112 / 4 ^ 2) % 2 ^ 2 = 3 :=
  div_four_pow_mod 2 2 112 3 (by norm_num) (by norm_num)

end PermanentSharpPCompleteOracleTest
