/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.IntervalFactor
meta import CSLibExt.Complexity.IntervalFactor

/-! # Closed interval, long binary borrow, exact-division and failed branches -/
open Cslib.Complexity.IntervalFactor
private def row (w n : Nat) := (List.range w).map fun j => n.testBit j
private def enc (w N L U : Nat) := triple (row w N) (row w L) (row w U)
private def test (w N L U d : Nat) := verify (enc w N L U) (row w d)
#guard test 5 30 5 6 5
#guard test 5 30 5 6 6
#guard !(test 5 30 7 9 8)
#guard !(test 5 30 7 9 5)
#guard !(test 5 30 6 5 6)
#guard test 5 31 31 31 31
#guard test 5 31 0 1 1
#guard test 3 0 2 6 5
#guard !(test 3 0 0 0 0)
#guard !(verify (enc 3 6 2 4 ++ [true]) (row 3 3))
#guard !(verify (enc 3 6 2 4) (row 4 3))
#guard !(verify [] [])
#guard divide (row 8 219) (row 5 17) == (row 8 12,row 5 15)
#guard divide (row 4 3) (row 5 17) == (row 4 0,row 5 3)
#guard audit (enc 5 30 7 9) (row 5 8) == (false,680)
#guard audit (enc 5 30 5 6) (row 5 5) == (true,680)
#guard audit (enc 5 30 5 6) (List.replicate 100 true) == (false,320)
-- An exact divisor just above the upper endpoint fails; the same divisor passes once the
-- upper endpoint reaches it.
#guard test 3 6 1 3 3
#guard !(test 3 6 1 2 3)
-- A divisor that passes at full width fails when its witness is one bit short.
#guard test 3 6 2 4 3
#guard !(verify (enc 3 6 2 4) (row 2 3))
-- A two-bit trailing fragment after the interleaved tracks fails.
#guard !(verify (enc 3 6 2 4 ++ [true, false]) (row 3 3))
