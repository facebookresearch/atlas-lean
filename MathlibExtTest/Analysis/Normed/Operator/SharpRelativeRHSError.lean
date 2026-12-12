/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Normed.Operator.SharpRelativeRHSError
import Mathlib.Analysis.Complex.Basic

namespace MathlibExtTest.Analysis.Normed.Operator.SharpRelativeRHSError

-- For a complex isomorphism, the perturbation for one percent relative error is nonzero and
-- the relative change in the solution is exactly one percent of the condition number.
example {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [Nontrivial E] [NormedAddCommGroup F] [NormedSpace ℂ F] (A : E ≃L[ℂ] F) :
    ∃ b d : F, b ≠ 0 ∧ d ≠ 0 ∧ ‖d‖ / ‖b‖ = 1 / 100 ∧
      ‖A.symm d‖ / ‖A.symm b‖ =
        (‖A.toContinuousLinearMap‖ * ‖A.symm.toContinuousLinearMap‖) / 100 := by
  obtain ⟨b, hb, h⟩ := A.exists_rhs_attaining_relative_error
  obtain ⟨d, hd, he⟩ := h (1 / 100) (by norm_num)
  refine ⟨b, d, hb, ?_, hd, ?_⟩
  · intro h0
    norm_num [h0] at hd
  · simpa [div_eq_mul_inv] using he

-- The identity on the real plane with its product (maximum) norm has amplification one.
example : ∃ b : ℝ × ℝ, b ≠ 0 ∧ ∃ d : ℝ × ℝ,
    ‖d‖ / ‖b‖ = (1 / 2 : ℝ) ∧
      ‖(ContinuousLinearEquiv.refl ℝ (ℝ × ℝ)).symm d‖ / ‖b‖ = 1 / 2 := by
  let A := ContinuousLinearEquiv.refl ℝ (ℝ × ℝ)
  obtain ⟨b, hb, h⟩ := A.exists_rhs_attaining_relative_error
  obtain ⟨d, hd, he⟩ := h (1 / 2) (by norm_num)
  exact ⟨b, hb, d, hd, by simpa [A] using he⟩

end MathlibExtTest.Analysis.Normed.Operator.SharpRelativeRHSError
