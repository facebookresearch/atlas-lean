/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.MechanismDesign.GeneralizedWelfare.Encoding
meta import CSLibExt.Algorithms.Lean.MechanismDesign.GeneralizedWelfare.Encoding

/-! # Tests for the self-delimiting codes

Round trips and rejections of the decoders, the frame order of a rational, the sizes `listBits`
and `tableBits`, both clauses of `Consumes` on concrete inputs (a failure at the end of the
input, failing probes on a lone bit and on an invalid pair, and a success that leaves a suffix),
the tick count of the denominator scan, and the dependence of list decoding on the supplied
length. The `example`s are checked by the kernel.
-/

namespace CSLibExtTest.Algorithms.Lean.MechanismDesign.GeneralizedWelfare.Encoding

open CSLibExt.Algorithms.Lean.MechanismDesign.GeneralizedWelfare.BitCost
open CSLibExt.Algorithms.Lean.MechanismDesign.GeneralizedWelfare.Encoding

/-- `-3 / 2` as `((0, 11), 01)` little-endian. -/
def q : BQ := (([], [true, true]), [false, true])

#guard encBits [true, false] == [false, true, false, false, true, true]
#guard (decBitsT (encBits [true, false] ++ [true])).ret == some ([true, false], [true])
#guard (decBitsT (encBits [true, false] ++ [true])).time == 3
#guard (decBitsT [true, false, true]).ret == none
#guard (decQT (encQ q ++ [false])).ret == some (q, [false])
-- a zero denominator is rejected
#guard (decQT (encQ (([true], []), [false, false]))).ret == none
#guard (decQT (encQ (([true], []), []))).ret == none
#guard (decQsT 2 (encQs [q, q])).ret == some ([q, q], [])
-- fewer entries than declared
#guard (decQsT 3 (encQs [q, q])).ret == none
#guard (decRowsT 2 1 (encRows [[q], [q]])).ret == some ([[q], [q]], [])
#guard (decUnaryT (encUnary 3 ++ [true])).ret == some (3, [true])
#guard (encQ q).length == 2 * bitsQ q + 4

example (rest : List Bool) : (decQT (encQ q ++ rest)).ret = some (q, rest) :=
  decQT_enc q (by unfold Pos; decide) rest

/-! ### Frame order of a rational -/

/-- The positive-part frame `1 1`, then the negative-part frame `0 1 0 1 1 1`, then the
denominator frame `0 0 0 1 1 1`. -/
example : encQ q = encBits [] ++ encBits [true, true] ++ encBits [false, true] := rfl

example : encQ q = [true, true, false, true, false, true, true, true,
    false, false, false, true, true, true] := by decide +kernel

/-! ### Sizes -/

/-- `bitsQ q = 0 + 2 + 2 + 1 = 5`, so two copies have size `10`. -/
example : listBits [q, q] = 10 := by decide +kernel

/-- The empty row is charged `1`, the row `[q]` is charged `5 + 1`. -/
example : tableBits [[], [q]] = 7 := by decide +kernel

example : tableBits [[]] = 1 := by decide +kernel

/-- Size and code length differ: `encQs [q, q]` has `2 * 10 + 4 * 2 = 28` symbols. -/
example : (encQs [q, q]).length = 28 ∧ (encQs [q, q]).length = 2 * listBits [q, q] + 4 * 2 := by
  decide +kernel

/-! ### Both clauses of `Consumes`, on concrete inputs -/

/-- Failure at the end of the input: one tick for the failing probe, the `+ 1` of the first
clause; the second clause is vacuous. -/
example : (decBitsT []).ret = none ∧ (decBitsT []).time = 1 := by decide +kernel

example : (decBitsT []).time ≤ ([] : List Bool).length + 1 := (decBitsT_consumes []).1

/-- A lone final bit is not a pair: one tick and failure. -/
example : (decBitsT [true]).ret = none ∧ (decBitsT [true]).time = 1 := by decide +kernel

/-- The invalid pair `1 0`: one tick and failure. -/
example : (decBitsT [true, false, true]).ret = none ∧ (decBitsT [true, false, true]).time = 1 := by
  decide +kernel

/-- An empty unary input: one tick and failure. -/
example : (decUnaryT []).ret = none ∧ (decUnaryT []).time = 1 := by decide +kernel

/-- After two data pairs the input ends: three ticks on four symbols, a failing probe last. -/
example : (decBitsT [false, true, false, false]).ret = none ∧
    (decBitsT [false, true, false, false]).time = 3 := by decide +kernel

/-- A success that leaves the suffix `[true]`: three ticks, and `3 + 1 ≤ 7`. -/
example : (decBitsT (encBits [true, false] ++ [true])).ret = some ([true, false], [true]) ∧
    (decBitsT (encBits [true, false] ++ [true])).time = 3 ∧
    (encBits [true, false] ++ [true]).length = 7 := by decide +kernel

example : (decBitsT (encBits [true, false] ++ [true])).time + [true].length ≤
    (encBits [true, false] ++ [true]).length :=
  (decBitsT_consumes _).2 [true, false] _ (by decide +kernel)

/-- A rational followed by the suffix `[false]`: the success clause of `Consumes` for `decQT`. -/
example : (decQT (encQ q ++ [false])).time + [false].length ≤ (encQ q ++ [false]).length :=
  (decQT_consumes _).2 q _ rfl

/-- Ticks: `1` for the empty positive part, `3` and `3` for the two-bit frames, and `2` for the
scan of the denominator `0 1`, which stops at its second bit. -/
example : (decQT (encQ q ++ [false])).time = 9 ∧ (encQ q ++ [false]).length = 15 := by
  decide +kernel

/-! ### The denominator scan stops at the first set bit -/

/-- The scan examines one bit of `1 0 0` and all three bits of `0 0 0`. -/
example : (anyTrueT [true, false, false]).time = 1 ∧ (anyTrueT [false, false, false]).time = 3 := by
  decide +kernel

/-- Decoding the denominator `1 0 0` costs four ticks for its frame plus one for the scan. -/
example : (decDenT (encBits [true, false, false])).ret = some ([true, false, false], []) ∧
    (decDenT (encBits [true, false, false])).time = 5 := by decide +kernel

/-- A zero denominator `0 0 0` is scanned to the end, then rejected. -/
example : (decDenT (encBits [false, false, false])).ret = none ∧
    (decDenT (encBits [false, false, false])).time = 7 := by decide +kernel

/-! ### List codes need a supplied length -/

/-- `encQs [q]` is a proper prefix of `encQs [q, q]`. -/
example : encQs [q, q] = encQs [q] ++ encQ q := by decide +kernel

/-- With length `1` supplied, the decoder reads one entry and leaves the second as a suffix; with
length `2` it reads both. -/
example : (decQsT 1 (encQs [q, q])).ret = some ([q], encQ q) ∧
    (decQsT 2 (encQs [q, q])).ret = some ([q, q], []) := ⟨rfl, rfl⟩

end CSLibExtTest.Algorithms.Lean.MechanismDesign.GeneralizedWelfare.Encoding
