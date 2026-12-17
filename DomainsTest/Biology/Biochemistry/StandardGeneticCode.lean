/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Biochemistry.StandardGeneticCode

/-! # Regression checks for the standard genetic code -/

open WantedExt.Biology.StandardGeneticCodeWanted

example : standardGeneticCode.val ![0, 3, 2] = some .met :=
  (standardGeneticCode.property _ _).mpr (by decide)

example : standardGeneticCode.val ![3, 0, 2] = none :=
  (standardGeneticCode.property _ _).mpr (by decide)

example : standardGeneticCode.val ![3, 2, 2] = some .trp :=
  (standardGeneticCode.property _ _).mpr (by decide)
