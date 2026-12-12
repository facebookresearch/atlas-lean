/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.AreasBetweenCosinesTendstoCosPowAreaOfEven

/-!
# Tests for limiting areas between even cosine powers

The theorem gives the limits at exponents zero, two, four, six, and eight. The last
two cases exercise both terms in the respective binomial sums.

Source: Muhammad Adam Dombrowski and Gregory Dresden, *Areas Between Cosines*,
Journal of Integer Sequences 28 (2025), Article 25.2.3, Theorem 2
(`jis-2025-25.2.3-thm-2`).
-/

namespace MathlibExtTest.Analysis.AreasBetweenCosinesTendstoCosPowAreaOfEven

public section

open MetaMathlibExt Real Filter Topology

example : Tendsto (cosPowArea 0) atTop (𝓝 0) := by
  simpa using (tendsto_cosPowArea_of_even 0).2 rfl

example : Tendsto (cosPowArea 2) atTop (𝓝 (4 / π)) := by
  convert (tendsto_cosPowArea_of_even 2).1 rfl using 2
  norm_num [Finset.sum_range_succ, Nat.choose]
  ring

example : Tendsto (cosPowArea 4) atTop (𝓝 (4 / π)) := by
  convert (tendsto_cosPowArea_of_even 4).2 rfl using 2
  norm_num [Finset.sum_range_succ, Nat.choose]
  ring

example : Tendsto (cosPowArea 6) atTop (𝓝 (34 / (9 * π))) := by
  convert (tendsto_cosPowArea_of_even 6).1 rfl using 2
  norm_num [Finset.sum_range_succ, Nat.choose]
  ring

example : Tendsto (cosPowArea 8) atTop (𝓝 (32 / (9 * π))) := by
  convert (tendsto_cosPowArea_of_even 8).2 rfl using 2
  norm_num [Finset.sum_range_succ, Nat.choose]
  ring

end

end MathlibExtTest.Analysis.AreasBetweenCosinesTendstoCosPowAreaOfEven
