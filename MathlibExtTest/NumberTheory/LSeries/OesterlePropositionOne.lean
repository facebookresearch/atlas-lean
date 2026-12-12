/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.LSeries.OesterlePropositionOne

/-!
# Oesterlé's Proposition 1: API checks
-/

@[expose] public section

open MetaMathlibExt

#check @oesterle_proposition_one

/-- Proposition 1 for `d = 3`, `R = {x² + xy + y²}`, `M = U = 1`, `σ = 2`. -/
example := oesterle_proposition_one {(1, 1, 1)} (d := 3) (by norm_num) (by decide) one_pos one_pos
  (σ := 2) one_lt_two

#check @MetaMathlibExt.exists_oesterle_proposition_one_of_reducedForms
