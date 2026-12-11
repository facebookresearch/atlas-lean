/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.WalshOutputCovarianceKernel
import Mathlib.Tactic.NormNum

open BooleanCube Finset
open scoped BigOperators

example {n : ℕ} {I : Type*} [Fintype I] (f : I → BoolCube n → ℝ) (v : I → ℝ)
    (h : ∀ S : Finset (Fin n), S.Nonempty → (∑ i, v i * boolFourierCoeff n (f i) S) = 0) :
    ∃ c : ℝ, ∀ x, (∑ i, v i * f i x) = c := by
  have b := walsh_output_covariance_kernel f v
  exact b.2.2.2.mp (b.2.2.1.mpr h)
