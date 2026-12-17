/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.QuadraticForms.SmallClassNumbers

open MetaMathlibExt

example : (2, -1, 4) ∈ reducedFormsOfDiscriminant (-31) := by
  rw [reducedForms_neg_forty_neg_thirtyOne_neg_eightyFour.2.1]
  decide

example : (5, -4, 5) ∉ reducedFormsOfDiscriminant (-84) := by
  rw [reducedForms_neg_forty_neg_thirtyOne_neg_eightyFour.2.2.1]
  decide
