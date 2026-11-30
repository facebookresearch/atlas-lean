/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ModularForms.HeckeMultiplicative

open MetaMathlibExt.HeckeMultiplicative

-- `heckeSeq x y 2 = x² - y`.
example (x y : ℤ) : heckeSeq x y 2 = x ^ 2 - y := by
  simp [heckeSeq]
  ring
