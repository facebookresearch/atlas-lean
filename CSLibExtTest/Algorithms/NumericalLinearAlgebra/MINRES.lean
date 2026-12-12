/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.NumericalLinearAlgebra.MINRES

/-! # Boundary cases for the MINRES relative residual bound -/

open Matrix WithLp MathlibExt.LinearAlgebra.Matrix.ConjugateGradient
open Cslib.Algorithms.NumericalLinearAlgebra.GMRES

-- The zero-step bound still applies if the condition number is one (zero to the power zero).
example {n : ℕ} (hn : 0 < n) {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    {b : Fin n → ℝ} (hb : b ≠ 0) :
    ∃ x, IsGMRESIterate A b 0 0 x ∧ ‖toLp 2 (b - A *ᵥ x)‖ / ‖toLp 2 b‖ ≤ 2 := by
  obtain ⟨x, hx⟩ := exists_isGMRESIterate A b 0 0
  exact ⟨x, hx, by simpa using minres_relativeResidual_le_condNum hn hA hb hx⟩

-- Once a step is available, condition number one gives an exact solution, not just a bound.
example {n m : ℕ} (hn : 0 < n) (hm : 0 < m) {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    (hκ : condNum hA = 1) {b x : Fin n → ℝ} (hb : b ≠ 0) (hx : IsGMRESIterate A b 0 m x) :
    A *ᵥ x = b := by
  have h := minres_relativeResidual_le_condNum hn hA hb hx
  have hzero : ‖toLp 2 (b - A *ᵥ x)‖ / ‖toLp 2 b‖ ≤ 0 := by simpa [hκ, hm.ne'] using h
  have hb' : 0 < ‖toLp 2 b‖ := norm_pos_iff.mpr (by simpa using hb)
  have hz : ‖toLp 2 (b - A *ᵥ x)‖ = 0 := le_antisymm (by simpa using (div_le_iff₀ hb').mp hzero)
    (norm_nonneg _)
  have hres : b - A *ᵥ x = 0 := congrArg ofLp (norm_eq_zero.mp hz)
  exact (sub_eq_zero.mp hres).symm
