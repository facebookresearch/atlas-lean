/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module
import CSLibExt.Algorithms.Lean.Online.KServerLowerBound
import Mathlib.Tactic

@[expose] public section

namespace CslibTest

#check Cslib.Algorithms.Lean.Online.KServer.uniform
#check Cslib.Algorithms.Lean.Online.KServer.uniform_d
#check Cslib.Algorithms.Lean.Online.KServer.matchDist_ge_one_of_not_cover
#check Cslib.Algorithms.Lean.Online.KServer.pagerOf
#check Cslib.Algorithms.Lean.Online.KServer.pagerOf_misses_le_algCost
#check Cslib.Algorithms.Lean.Online.KServer.additiveLowerBound_uniform_of_optCost_le_misses
#check Cslib.Algorithms.Lean.Online.KServer.matchDist_update_uniform
#check Cslib.Algorithms.Lean.Online.KServer.exists_step_of_Tr
#check Cslib.Algorithms.Lean.Online.KServer.exists_trace_of_MTr
#check Cslib.Algorithms.Lean.Online.KServer.optCost_uniform_le_furthest
#check Cslib.Algorithms.Lean.Online.KServer.additiveLowerBound_uniform

example : (Cslib.Algorithms.Lean.Online.KServer.uniform 3).d 0 1 = (1 : ℚ) := by decide

end CslibTest
