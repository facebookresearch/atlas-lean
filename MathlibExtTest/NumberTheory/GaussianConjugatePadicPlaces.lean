/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.GaussianConjugatePadicPlaces

#print axioms Padic.gaussian_conjugate_padic_absolute_values_two_three_five

section

variable {L : Type*} [NormedField L] [IsUltrametricDist L]

-- The equality branch at two.
example [NormedAlgebra ℚ_[2] L] [Normal ℚ_[2] L] (t : L) (ht : t ^ 2 = -1) (a b : ℚ_[2]) :
    ‖algebraMap ℚ_[2] L a + algebraMap ℚ_[2] L b * t‖ =
      ‖algebraMap ℚ_[2] L a - algebraMap ℚ_[2] L b * t‖ :=
  (Padic.gaussian_conjugate_padic_absolute_values_two_three_five 2 t ht).1 (Or.inl rfl) a b

-- The equality branch at three.
example [NormedAlgebra ℚ_[3] L] [Normal ℚ_[3] L] (t : L) (ht : t ^ 2 = -1) (a b : ℚ_[3]) :
    ‖algebraMap ℚ_[3] L a + algebraMap ℚ_[3] L b * t‖ =
      ‖algebraMap ℚ_[3] L a - algebraMap ℚ_[3] L b * t‖ :=
  (Padic.gaussian_conjugate_padic_absolute_values_two_three_five 3 t ht).1 (Or.inr rfl) a b

-- At five, `2 + t` and `2 - t` have different norms.
example [Fact (Nat.Prime 5)] [NormedAlgebra ℚ_[5] L] [Normal ℚ_[5] L] (t : L)
    (ht : t ^ 2 = -1) : ‖2 + t‖ ≠ ‖2 - t‖ := by
  rcases (Padic.gaussian_conjugate_padic_absolute_values_two_three_five 5 t ht).2 rfl with
    ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> rw [h₁, h₂] <;> norm_num

-- At five, applying the theorem to `-t` swaps the two values.
example [Fact (Nat.Prime 5)] [NormedAlgebra ℚ_[5] L] [Normal ℚ_[5] L] (t : L)
    (ht : t ^ 2 = -1) (h : ‖2 + t‖ = 1) : ‖2 + -t‖ = 1 / 5 := by
  have ht' : (-t) ^ 2 = -1 := by rw [neg_sq, ht]
  rcases (Padic.gaussian_conjugate_padic_absolute_values_two_three_five 5 (-t) ht').2 rfl with
    ⟨_, h₂⟩ | ⟨h₁, _⟩
  · rw [sub_neg_eq_add, h] at h₂; norm_num at h₂
  · exact h₁

end
