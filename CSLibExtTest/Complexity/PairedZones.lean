/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.PairedZones
meta import CSLibExt.Complexity.PairedZones

/-! # Check the returned center, both bank orders, reversals, and carry volumes -/
open Cslib.Complexity.PairedZones
private def window : Banks Nat 2 := (.split 1 2,(.split (3,4) (5,6),()))
private def probe (ops : List (Bool × Nat)) := (run window 0 ops).map fun (v,z,c) =>
  (v,bank false z,bank true z,c)
#guard bank false window == [1,3,4]
#guard bank true window == [2,5,6]
#guard probe [(true,9)] == some (2,[9,1,3,4],[5,6],1)
#guard probe [(true,9),(true,8)] == some (5,[8,9,1,3,4],[6],4)
#guard probe [(true,9),(true,8),(false,7)] == some (8,[9,1,3,4],[7,6],5)
#guard probe [(false,9),(false,8)] == some (3,[4],[8,9,2,5,6],4)
#guard (probe (List.replicate 4 (true,0))).isNone
#guard ((run (centered 0 3) 0 (List.replicate 7 (true,1))).map fun t => t.2.2) == some 17
#guard ((run (centered 0 0) 0 []).map fun t => t.2.2) == some 0
