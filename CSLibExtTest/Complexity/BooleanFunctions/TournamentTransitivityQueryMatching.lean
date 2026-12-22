/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.BooleanFunctions.TournamentTransitivityQueryMatching
public meta import CSLibExt.Complexity.BooleanFunctions.TournamentTransitivityQueryMatching

open TournamentProbe
#guard (pairs 5).card == 10
example : beats {(0,2)} 0 1 ∧ beats {(0,2)} 1 2 ∧ ¬beats {(0,2)} 0 2 := by unfold beats; decide
example : beats {(0,1),(1,2)} 2 1 ∧ beats {(0,1),(1,2)} 1 0 ∧
    ¬beats {(0,1),(1,2)} 2 0 := by unfold beats; decide
#guard ((pairs 5) \ {(0,1),(2,3)}).card == 8
