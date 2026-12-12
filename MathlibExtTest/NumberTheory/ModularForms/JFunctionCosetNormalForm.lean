/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ModularForms.JFunctionCosetNormalForm

open scoped MatrixGroups
open UpperHalfPlane

/-- The diagonal entries `a, d` given by the theorem satisfy `a, d > 0` and `a d = N`. -/
example (N : ℕ) [NeZero N] (γ : SL(2, ℤ)) :
    ∃ a d : ℤ, 0 < a ∧ 0 < d ∧ a * d = N := by
  obtain ⟨a, b, d, ha, hd, -, had, -⟩ := WLight.exists_jFunction_heckeDiagMatrix_smul_eq N γ
  exact ⟨a, d, by exact_mod_cast ha, by exact_mod_cast hd, had⟩

/-- For `γ = 1`, `j(Nτ) = j((aτ + b)/d)` for some integers `a, b, d` with `a, d > 0`. -/
example (N : ℕ) [NeZero N] (τ : ℍ) : ∃ a b d : ℤ, ∃ (ha : 0 < (a : ℝ)) (hd : 0 < (d : ℝ)),
    WLight.jFunction (ModularForm.heckeDiagMatrix N • τ) =
      WLight.jFunction (ModularForm.upperTriangularGL a b d (mul_pos ha hd).ne' • τ) := by
  obtain ⟨a, b, d, ha, hd, -, -, h⟩ := WLight.exists_jFunction_heckeDiagMatrix_smul_eq N 1
  exact ⟨a, b, d, ha, hd, by simpa using h τ⟩
