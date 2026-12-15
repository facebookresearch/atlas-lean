/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.Parameterized.PermutationConsensusKernel

/-! Tests for the stream scans and loops behind the polynomial-time row maps: binary successor,
length comparison, equality of strings, the recognizer of word-list codes, the field extraction of
`StreamScan`, and the loop over the blocks of a string. -/

namespace Cslib.Complexity.PermutationConsensus.Machine

open MetaMathlibExt.BitstringEncoding (bitEncode delimit)
open Computability (encodeNat)
open Cslib.Complexity.PolynomialEncoding.StreamScan

/-- Binary successor on the little-endian numerals, including the carry out of all ones. -/
example : binSucc (encodeNat 0) = encodeNat 1 ∧ binSucc (encodeNat 7) = encodeNat 8 ∧
    binSucc (encodeNat 10) = encodeNat 11 := by decide

/-- Length comparison reads a single flag. -/
example : gtOf (fun x => x) (fun _ => []) [true] = [true] ∧
    gtOf (fun x => x) (fun x => x) [true] = [false] ∧
    gtOf (fun _ => []) (fun x => x) [true] = [false] := by decide

/-- The unary string of a given length. -/
example : onesOf [false, false, true] = [true, true, true] ∧ onesOf [] = [] := by decide

/-- The last bit, false for the empty string. -/
example : lastBit [true, false] = [false] ∧ lastBit [false, true] = [true] ∧
    lastBit [] = [false] := by decide

/-- Conditional copy: keep the tail after a set flag, drop it after a clear flag. -/
example : condCopy [true, false, true] = [false, true] ∧ condCopy [false, true] = [] := by decide

/-- Whether some bit is set. -/
example : anyTrue [] = [false] ∧ anyTrue [false, true] = [true] ∧
    anyTrue [false, false] = [false] := by decide

/-- String equality needs equal length and no differing bit. -/
example : gEq (pk [true, false] [] [] [true, false] []) = [true] ∧
    gEq (pk [true, false] [] [] [true] []) = [] ∧
    gEq (pk [true] [] [] [false] []) = [] ∧
    gEq (pk [] [] [] [] []) = [true] := by decide

/-- The recognizer of the code of a word list: valid, empty, unterminated and malformed inputs. -/
example : validFlag [] = [true] ∧ validFlag [true] = [false] ∧ validFlag [false] = [true] ∧
    validFlag (bitEncode ([[true, false], []] : List (List Bool))) = [true] ∧
    validFlag [true, false, false] = [false] := by decide

/-- The first field of a framed string and the suffix after it. -/
example : field true false (delimit [true, false] ++ [true]) = [true, false] ∧
    field false true (delimit [true, false] ++ [true]) = [true] := by decide

/-- The loop over the blocks of a string runs the step once for each block, with the index. -/
example : loopOn (fun _ => [true]) (blocksOf [[], [true], [false, false]]) =
    [true, true, true] := by
  rw [loopOn_blocks]; decide

end Cslib.Complexity.PermutationConsensus.Machine
