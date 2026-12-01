/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ModularForms.IrreducibilityWeightOne

open MetaMathlibExt.IrreducibilityWeightOne

-- `|u + v|² = 2 + 2 Re (u / v)` on the unit circle, at `u = v = 1`.
example : ‖(1 : ℂ) + 1‖ ^ 2 = 2 + 2 * ((1 : ℂ) / 1).re :=
  norm_add_sq_of_norm_eq_one (by simp) (by simp)
