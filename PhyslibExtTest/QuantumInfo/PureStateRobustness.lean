/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import PhyslibExt.QuantumInfo.PureStateRobustness
import Mathlib.LinearAlgebra.Matrix.Notation

open Matrix PhyslibExt.QuantumInfo.PureStateRobustness
open scoped Matrix

namespace PhyslibExtTest.QuantumInfo.PureStateRobustness

/-- Embed the two Schmidt slots in a qutrit, leaving its middle basis direction unused. -/
private def V : Matrix (Fin 3) (Fin 2) ℂ := !![1, 0; 0, 0; 0, Complex.I]

private lemma iso : Vᴴ * V = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    norm_num [V, conjTranspose_apply, Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply]

/-- A rectangular, nonmaximally entangled state with a complex coefficient. -/
private noncomputable def ψ : Ket (Fin 2 × Fin 3) :=
  ⟨fun ij ↦ !![3 / 5, 0, 0; 0, 0, (4 / 5 : ℂ) * Complex.I] ij.1 ij.2, by
    norm_num [Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_two, norm_mul, norm_div]⟩

/-- The two nonzero Schmidt coefficients of the test state. -/
private noncomputable def s : Fin 2 → ℝ := ![3 / 5, 4 / 5]

-- Every noise state, including an entangled one, needs weight at least 24/25. A separable
-- state works at exactly 24/25; the assertion is an attained minimum, not merely an infimum.
example : IsLeast {t : ℝ | ∃ τ, FeasibleNoise (MState.pure ψ) τ t} (24 / 25) ∧
    ∃ τ, τ.IsSeparable ∧ FeasibleNoise (MState.pure ψ) τ (24 / 25) := by
  have h := isLeast_pure ψ (1 : Matrix (Fin 2) (Fin 2) ℂ) V s (by simp) iso
    (by intro i; fin_cases i <;> norm_num [s]) (by
      intro i j; fin_cases i <;> fin_cases j <;>
        norm_num [ψ, Ket.apply, s, Fin.sum_univ_two, Matrix.one_apply, V, mul_comm])
  norm_num [s, Fin.sum_univ_two] at h; exact h

-- A zero Schmidt coefficient must not lead to a division by zero when constructing the
-- optimal noise. The two-slot decomposition of this product ket has robustness zero.
example : let ρ := MState.pure (Ket.basis ((0 : Fin 2), (0 : Fin 3)))
    IsLeast {t : ℝ | ∃ τ, FeasibleNoise ρ τ t} 0 ∧ ∃ τ, τ.IsSeparable ∧ FeasibleNoise ρ τ 0 := by
  dsimp only
  have h := isLeast_pure (Ket.basis ((0 : Fin 2), (0 : Fin 3))) (1 : Matrix (Fin 2) (Fin 2) ℂ)
    V ![(1 : ℝ), 0] (by simp) iso (by intro i; fin_cases i <;> norm_num) (by
      intro i j; fin_cases i <;> fin_cases j <;>
        norm_num [Ket.basis, Ket.apply, Fin.sum_univ_two, Matrix.one_apply, V])
  simpa [Fin.sum_univ_two] using h

end PhyslibExtTest.QuantumInfo.PureStateRobustness
