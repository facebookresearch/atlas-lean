/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.Ramanujan.ReciprocalPi1103

namespace MathlibExtTest.Analysis.Ramanujan

open MathlibExt.Analysis.Ramanujan

-- A client can use the factorial form directly, without importing the proof's auxiliary modules.
example : HasSum (fun n : ℕ => (2 * Real.sqrt 2 / 9801) *
    ((4 * n).factorial * (1103 + 26390 * (n : ℝ)) / ((n.factorial : ℝ) ^ 4 * 396 ^ (4 * n))))
    (1 / Real.pi) := by
  simpa only [ramanujan1103Term, one_div] using hasSum_ramanujan1103_inv_pi

example : ¬ HasSum (fun n : ℕ => (2 * Real.sqrt 2 / 9801) * ramanujan1103Term n)
    (Real.pi⁻¹ + 1) := by
  intro h
  exact (lt_add_one (Real.pi⁻¹)).ne (hasSum_ramanujan1103_inv_pi.unique h)

end MathlibExtTest.Analysis.Ramanujan
