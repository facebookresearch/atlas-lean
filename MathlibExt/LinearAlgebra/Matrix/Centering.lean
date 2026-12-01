/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Basic

/-!
# Centering matrix

The symmetric centering matrix `I - (|ι| : ℝ)⁻¹ • J` on a finite index type `ι`.
-/

@[expose] public section

namespace Matrix

/-- The centering matrix `I - (|ι| : ℝ)⁻¹ • J`, where every entry of `J` is one. -/
noncomputable def centering (ι : Type*) [Fintype ι] [DecidableEq ι] : Matrix ι ι ℝ :=
  1 - (Fintype.card ι : ℝ)⁻¹ • Matrix.of fun _ _ => (1 : ℝ)

@[simp] theorem transpose_centering (ι : Type*) [Fintype ι] [DecidableEq ι] :
    (centering ι)ᵀ = centering ι := by
  ext i j
  simp [centering, Matrix.one_apply, eq_comm]

end Matrix
