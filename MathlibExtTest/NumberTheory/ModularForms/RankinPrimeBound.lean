/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ModularForms.RankinPrimeBound

open MetaMathlibExt.RankinPrimeBound

-- `-log (1 - x) ≤ 2x` at `x = 0`.
example : -Real.log (1 - 0) ≤ 2 * 0 :=
  neg_log_one_sub_le le_rfl (by norm_num)
