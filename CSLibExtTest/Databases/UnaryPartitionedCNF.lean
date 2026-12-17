/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Databases.UnaryPartitionedCNF

/-! # Row order, empty parts and malformed queries -/

open Cslib.Databases.PositivePartitionedCNF Cslib.Complexity.Classes
open MetaMathlibExt.BitstringEncoding

-- The asymmetry makes a column-major traversal observable.
private def sample : Fin 2 → Fin 3 → Bool := fun i j => decide (i.val + 1 = j.val)

example : encodeUnaryTable sample =
    [true, true, false, true, true, true, false, false, true, false, false, false, true] := by
  decide

-- Two disjoint positive clauses, with one isolated variable: 3 * 3 * 2 choices.
example : positivePartitionedTwoCNFCount (encodeUnaryTable sample) = 18 := by
  rw [count_encodeUnaryTable]
  decide

example : unaryToFramed [false, true, true, false] =
    encode (m := 0) (n := 2) (fun _ _ => false) := by
  decide

example : positivePartitionedTwoCNFCount (encodeUnaryTable (m := 3) (n := 0) (fun _ _ => true)) =
    8 := by
  rw [count_encodeUnaryTable]
  decide

example : positivePartitionedTwoCNFCount [false, false] = 1 := by
  exact (count_encodeUnaryTable (m := 0) (n := 0) (fun _ _ => true)).trans (by decide)

-- Missing terminator, truncated payload, and extra bit respectively.
example : unaryToFramed [true, false, true] = [] := by decide
example : unaryToFramed [true, false, true, false] = [] := by decide
example : unaryToFramed [false, false, false] = [] := by decide

-- A decoded pair is not enough: the header must be unary and every row rectangular.
example : framedToUnary (bitEncode ([false], [[true]])) = [] := by decide
example : framedToUnary (bitEncode ([true], [[true], []])) = [] := by decide
example : framedToUnary [] = [] := by decide

example : (framedToUnary (encode sample)) = encodeUnaryTable sample := by decide
