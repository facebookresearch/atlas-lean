/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Algorithms.Lean.Probability.SeededOpponentGroupMinimumLaw
public meta import CSLibExt.Algorithms.Lean.Probability.SeededOpponentGroupMinimumLaw

open SeedMin
private def cap (b : Bool) := if b then 2 else 1
#guard ways 3 cap ∅ 0 [some true,none,some false] == 2
#guard ways 3 cap ∅ 0 [some true,some false,none] == 2
#guard ways 3 cap ∅ 0 [some false,none,some true] == 0
