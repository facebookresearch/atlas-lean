/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Biochemistry.HiguchiRelease
import Mathlib.Tactic.NormNum

/-!
# Tests for Higuchi release from a planar matrix

With loading `A = 3`, solubility `C_s = 2` and `D = 1`, `(2 A - C_s) C_s D = 8` and the release
at `t = 2` is `√16 = 4`. The second example applies the theorem with `D = 2` at `t = 1`.
-/

namespace DomainsTest.Biology.Biochemistry.HiguchiRelease

open MathlibExt.Biology.Biochemistry.HiguchiRelease

example : Real.sqrt ((2 * 3 - 2) * 2 * 1 * 2) = 4 := by
  rw [show ((2 : ℝ) * 3 - 2) * 2 * 1 * 2 = 4 ^ 2 by norm_num]
  exact Real.sqrt_sq (by norm_num)

example (h : ℝ → ℝ) (hcont : ContinuousOn h (Set.Icc 0 1)) (h0 : h 0 = 0)
    (hpos : ∀ t ∈ Set.Ioc (0 : ℝ) 1, 0 < h t)
    (hderiv : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt (fun s => (3 - 2 / 2) * h s) (2 * 2 / h t) t) :
    (3 - 2 / 2) * h 1 = Real.sqrt ((2 * 3 - 2) * 2 * 2 * 1) :=
  higuchi_release 3 2 2 1 (by norm_num) (by norm_num) h hcont h0 hpos hderiv 1
    ⟨zero_le_one, le_rfl⟩

end DomainsTest.Biology.Biochemistry.HiguchiRelease
