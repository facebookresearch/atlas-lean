/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.PaddedSlowdown
meta import CSLibExt.Complexity.PaddedSlowdown

/-! # The inner existential seeks a counterexample, and the outer verifier negates the answer -/

open Cslib.Complexity.PaddedSlowdown

private def eitherBit : Local 1 0 := ⟨0,fun _ s => .inl (s 1 == some true || s 2 == some true)⟩
#guard run (counterProgram eitherBit) (packet [] [] [] []) [] == (true,12)
#guard (run (counterProgram eitherBit) (packet [false] [false] [false] []) [false]).1
#guard !(run (counterProgram eitherBit) (packet [false] [false] [false] []) [true]).1
#guard !(run (counterProgram eitherBit) (packet [false] [true] [false] []) [false]).1
#guard (run (counterProgram eitherBit) (packet [] [false] [] []) [true,true]).1

-- On these packets the counterexample exists exactly when the first witness bit is not true.
private def counterD := Code.seq (.unpack 0 2 3) (.seq (.unpack 3 4 5) (.flip 4 0))
#guard (run (reduced counterD 1 1 1) [true] [true]).1
#guard !(run (reduced counterD 1 1 1) [true] [false]).1
#guard !(run (reduced counterD 0 1 1) [true] [true]).1
-- Two labels; pop the top of the universal stack, then inspect the next bit. No unit-time
-- quantification is hidden in the matrix instruction. A missing transition tick is a timeout.
private def second : Local 2 0 := ⟨0,fun q s => if q = 0 then
  .inr (1,fun i => if i = 2 then some none else none) else .inl (s 2 == some true)⟩
#guard !(matrixValue second [] [] [false,true] [])
#guard matrixValue second [] [] [false,true] [false]
#guard !(matrixValue second [] [] [true,false] [false])
