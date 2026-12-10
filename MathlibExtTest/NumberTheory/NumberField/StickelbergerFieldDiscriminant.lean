/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.NumberField.StickelbergerFieldDiscriminant

open NumberField

example (K : Type*) [Field K] [NumberField K] : discr K % 4 ≠ 2 := by
  have := discr_mod_four_zero_or_one K; omega

#print axioms discr_mod_four_zero_or_one
