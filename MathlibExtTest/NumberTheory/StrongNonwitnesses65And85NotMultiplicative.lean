/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.StrongNonwitnesses65And85NotMultiplicative

open MetaMathlibExt

example : ¬IsStrongPseudoprime 85 69 := by
  apply (strong_nonwitnesses_65_and_85_not_multiplicative.2.1 69).not.mpr
  decide
