/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.NumberField.PureCubicTen

example {K : Type*} [Field K] [CharZero K] {θ : K} (h : θ ^ 3 = 10) :
    ∃ u : K, IsIntegral ℤ u ∧ u ∉ Algebra.adjoin ℤ {θ} :=
  ⟨_, NumberField.integral_notMem_cubeRootTen h⟩

#print axioms NumberField.integral_notMem_cubeRootTen
