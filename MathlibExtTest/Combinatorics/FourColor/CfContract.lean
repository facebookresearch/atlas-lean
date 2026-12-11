/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.FourColor.CfContract
import MathlibExt.Combinatorics.FourColor.BirkhoffValid

/-! # Kernel evaluation of configuration programs and contracts

Checks, by `decide +kernel`, the configuration syntax, the ring, kernel and contract sizes, face
masks, the contracted program `cfctr` and the contract validity test on two configurations of the
reducibility check, together with the Dyck numbers, `cpcard` and the first Birkhoff condition. -/

namespace MetaMathlibExt.FourColor

/-! ### Concrete syntax -/

example : (config% * 1 2 H 2 H Y).prog = [.h, .r 2, .h, .y] := by decide +kernel
example : (config% * 1 2 H 2 H Y).contractRef = [1, 2] := by decide +kernel
example : (config% * 1 2 H 2 H Y).sym = true := by decide +kernel
example : (config% H 2 H Y).sym = false := by decide +kernel
example : cprog% H 3 H 2 Y Y = [.h, .r 3, .h, .r 2, .y, .y] := by decide +kernel
example : parseConfig true [] [.r 1, .r 2, .h, .r 2, .h, .y] = config% * 1 2 H 2 H Y := by
  decide +kernel

/-! ### Sizes and contract masks -/

/-- A configuration with a contract of one edge. -/
def testConfig1 : Config := config% * 13 H 3 H 5 H 5 Y 4 H 4 Y 2 Y 1 Y

/-- A configuration with a contract of four edges and a triad. -/
def testConfig2 : Config := config% * 1 2 12 13 H 2 H 7 Y 5 H 1 Y 4 H 1 Y 4 Y 2 Y 2 Y

example : cprsize testConfig1.prog = 6 := by decide +kernel
example : cpksize testConfig1.prog = 4 := by decide +kernel
example : ctrmsize testConfig1.prog = 15 := by decide +kernel
example : ctrmask testConfig1.prog [13] =
    (List.range 15).map (· == 13) := by decide +kernel
example : (cfcontractMask testConfig2).count true = 4 := by decide +kernel

/-! ### Face masks -/

example : cpadj (cfmask1 testConfig1.prog 0) testConfig1.prog =
    ⟨[true, true, true, false, false, false], [false, false, true, true]⟩ := by decide +kernel
example : ctrband (cfcontractMask testConfig2) testConfig2.prog =
    ⟨[true, false, true, false, true, false, true, false], [true, false, false, true]⟩ := by
  decide +kernel
example : cptriad (ctrband (cfcontractMask testConfig2) testConfig2.prog) testConfig2.prog
    (cpksize testConfig2.prog) = true := by decide +kernel

/-! ### Contracted programs and the validity test -/

example : cfctr [false, false, false] [] [.y] = some [.y] := by decide +kernel
example : cfctr [true, false, false] [] [.y] = some [] := by decide +kernel
example : cfctr [true, true, false] [] [.y] = none := by decide +kernel
example : validCtrm (cfcontractMask testConfig1) testConfig1.prog = true := by decide +kernel
example : validCtrm (cfcontractMask testConfig2) testConfig2.prog = true := by decide +kernel
example : contractProg testConfig1 = some (cprog% H 3 H 5 H 5 Y 4 H 4 U 2 Y 1) := by
  decide +kernel
example : (contractProg testConfig2).isSome = true := by decide +kernel

/-! ### Dyck numbers, map sizes and the first Birkhoff condition -/

example : (List.range 9).map dyck = [1, 0, 1, 0, 2, 0, 5, 0, 14] := by decide +kernel
example : cpcard testConfig1.prog = 42 := by decide +kernel
example : birkhoffCheck1 4 1 [.h, .r 4, .y, .y, .y] = true := by decide +kernel

end MetaMathlibExt.FourColor
