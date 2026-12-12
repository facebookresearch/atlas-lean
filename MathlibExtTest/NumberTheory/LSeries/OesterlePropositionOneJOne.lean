/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.LSeries.OesterlePropositionOneJOne

/-!
# Oesterlé's Proposition 1 a): API checks
-/

@[expose] public section

open MetaMathlibExt

#check @oesterle_jOne_le

/-- The bound for `h = 1`, `d = 3`, `M = 1`, `U = 3`, `σ = 1`. -/
example := oesterle_jOne_le 1 (d := 3) (M := 1) (U := 3) (by norm_num) one_pos (by norm_num)
  (σ := 1) (by norm_num)

#check @MetaMathlibExt.exists_oesterle_jOne_le_of_reducedForms
