/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.DualNumberGaussTransformCollapsesToOneUnitFiber

open MetaMathlibExt

example {F : Type*} [Field F] [Fintype F] [DecidableEq F] (χ : MulChar F ℂ)
    (ψ : AddChar F ℂ) (hψ : ψ ≠ 1) {c : F} (hc : c ≠ 0) (u : F) :
    (∑ a : F, ∑ b : F, χ a * ψ (c * b / a) * ψ (u * a)) = 0 := by
  simpa using dual_number_gauss_transform_collapses_to_one_unit_fiber χ ψ hψ hc u 0
