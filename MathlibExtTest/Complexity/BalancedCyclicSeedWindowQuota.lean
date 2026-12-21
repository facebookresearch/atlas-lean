/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Complexity.BalancedCyclicSeedWindowQuota
public meta import MathlibExt.Complexity.BalancedCyclicSeedWindowQuota

open SeedWindow
private def q (i : Fin 5) := bit 5 2 i.val
#guard wins q 4 7 == 3
#guard wins q 0 5 == 2
#guard wins q 1 7 == 3
#guard wins q 0 7 == 2
#guard wins (fun i : Fin 3 => bit 3 3 i.val) 2 8 == 8
#guard wins (fun i : Fin 3 => bit 3 0 i.val) 0 7 == 0
