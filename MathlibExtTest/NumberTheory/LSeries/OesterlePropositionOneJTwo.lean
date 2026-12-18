/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.LSeries.OesterlePropositionOneJTwo

/-!
# Oesterlé's Proposition 1 b): API checks
-/

@[expose] public section

open MetaMathlibExt

#check @oesterle_jTwo_le

/-- The bound for `R = {x² + xy + y²}` (`a = 1`), `d = 3`, `M = 1`, `σ = 2`. -/
example := oesterle_jTwo_le {(1, 1, 1)} (by simp) (d := 3) (M := 1) (by norm_num) one_pos
  (σ := 2) one_lt_two

#check @MetaMathlibExt.oesterle_jTwo_le_of_reducedForms
