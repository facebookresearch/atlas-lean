/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Games.Go.RuleProfiles

@[expose] public section

namespace Go.KomiExamples

theorem zero_points : (Rules.areaPskNoSuicide (komi := 0)).komi2 = 0 := by
  norm_num [Rules.areaPskNoSuicide]

theorem six_and_half_points : (Rules.areaPskNoSuicide (komi := 6.5)).komi2 = 13 := by
  norm_num [Rules.areaPskNoSuicide]

/-- Chinese 3.75 zi corresponds to 7.5 points. -/
theorem seven_and_half_points : (Rules.areaPskNoSuicide (komi := 7.5)).komi2 = 15 := by
  norm_num [Rules.areaPskNoSuicide]

#print axioms zero_points
#print axioms six_and_half_points
#print axioms seven_and_half_points
end Go.KomiExamples
