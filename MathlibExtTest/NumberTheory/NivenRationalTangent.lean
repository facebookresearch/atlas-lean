/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.NivenRationalTangent

-- A line of slope 2 cannot make a rational multiple of π with the positive horizontal axis.
example (r : ℚ) (hc : Real.cos (r * Real.pi) ≠ 0) : Real.tan (r * Real.pi) ≠ 2 := by
  intro h
  have H := Real.rational_tan_rat_mul_pi (t := 2) hc (by simpa using h)
  norm_num at H
