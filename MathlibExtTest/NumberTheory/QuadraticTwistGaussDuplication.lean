/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.QuadraticTwistGaussDuplication

open MetaMathlibExt

example {K : Type*} [Field K] [Fintype K] [DecidableEq K] (h : ringChar K ≠ 2)
    (χ : MulChar K ℂ) (c : χ ≠ 1) (ψ : AddChar K ℂ) (s : ψ.IsPrimitive) :
    let η := (quadraticChar K).ringHomComp (Int.castRingHom ℂ)
    gaussSum (χ ^ 2) ψ * gaussSum η ψ = χ 2 ^ 2 * gaussSum χ ψ * gaussSum (χ * η) ψ := by
  have H := quadratic_twist_gauss_duplication h χ c ψ s
  simpa only [show (4 : K) = 2 ^ 2 by ring, map_pow] using H
