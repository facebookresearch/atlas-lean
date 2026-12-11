/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.QuantifierWorkspace
meta import CSLibExt.Complexity.QuantifierWorkspace

/-! # Nested quantified equality, root return, and live operand storage -/

open Cslib.Logic.PL Cslib.Complexity.QuantifierWorkspace
private def eqBits : Proposition (Fin 2) :=
  .and (.imp (.atom 0) (.atom 1)) (.imp (.atom 1) (.atom 0))

#guard run [false,true] (emit eqBits) 12 == none
#guard run [false,true] (emit eqBits) 13 == some true
#guard run [true,false] (emit eqBits) 13 == some false
#guard run [true,false] (emit eqBits) 15 == some false
#guard run [] (emit (.falsum : Proposition (Fin 0))) 1 == some false
-- At tick two both frames are live. Two postfix loads add two operand bits.
#guard usage [false,true] (emit eqBits) 2 2 == 6
#guard usage [false,true] (emit eqBits) 13 2 == 2
