/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.Height.ZhangZagierBoundsZhangZagierEssentialMinimumLeDresden2003

/-!
# Tests for Dresden's Zhang--Zagier upper bound

The upper bound gives a strict bound by two fifths and, together with nonnegativity, a closed
interval containing the essential minimum.
-/

namespace MathlibExtTest.NumberTheory.Height
namespace ZhangZagierBoundsZhangZagierEssentialMinimumLeDresden2003

open MathlibExt.NumberTheory.Height

example : zhangZagierEssentialMinimum < (2 / 5 : ℝ) := by
  exact lt_of_le_of_lt zhangZagierEssentialMinimum_le_dresden2003 (by norm_num)

example : zhangZagierEssentialMinimum ∈ Set.Icc (0 : ℝ) 0.39679 := by
  exact ⟨zero_le_zhangZagierEssentialMinimum, zhangZagierEssentialMinimum_le_dresden2003⟩

end ZhangZagierBoundsZhangZagierEssentialMinimumLeDresden2003
end MathlibExtTest.NumberTheory.Height
