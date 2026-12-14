/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.SesquilinearForm.Complexification

open TensorProduct
open scoped TensorProduct ComplexConjugate

namespace MathlibExtTest.LinearAlgebra.SesquilinearForm.Complexification

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

local notation "EC" => ℂ ⊗[ℝ] E

-- Expand both arguments. The imaginary sign is the one for conjugate linearity on the left.
example : ∃ H : EC →ₗ⋆[ℂ] EC →ₗ[ℂ] ℂ, ∀ u v w x : E,
    H (1 ⊗ₜ[ℝ] u + Complex.I ⊗ₜ[ℝ] v) (1 ⊗ₜ[ℝ] w + Complex.I ⊗ₜ[ℝ] x) =
      ↑(inner ℝ u w + inner ℝ v x) + Complex.I * ↑(inner ℝ u x - inner ℝ v w) := by
  obtain ⟨H, ⟨hH, -, -⟩, -⟩ := existsUnique_complexification_hermitian (E := E)
  refine ⟨H, fun u v w x ↦ ?_⟩
  have hI (v : E) : Complex.I ⊗ₜ[ℝ] v = Complex.I • ((1 : ℂ) ⊗ₜ[ℝ] v) := by simp [smul_tmul']
  simp only [hI, map_add, LinearMap.add_apply, LinearMap.map_smulₛₗ, LinearMap.smul_apply,
    map_smul, smul_eq_mul, Complex.conj_I, hH, Complex.ofReal_add, Complex.ofReal_sub]
  linear_combination - (inner ℝ v x : ℂ) * Complex.I_sq

-- The diagonal value computes the squared norm, without choosing coordinates or a basis of E.
example : ∃ H : EC →ₗ⋆[ℂ] EC →ₗ[ℂ] ℂ, H.IsSymm ∧ ∀ u v : E,
    H (1 ⊗ₜ[ℝ] u + Complex.I ⊗ₜ[ℝ] v) (1 ⊗ₜ[ℝ] u + Complex.I ⊗ₜ[ℝ] v) =
      ((‖u‖ ^ 2 + ‖v‖ ^ 2 : ℝ) : ℂ) := by
  obtain ⟨H, ⟨-, hs, hd⟩, -⟩ := existsUnique_complexification_hermitian (E := E)
  refine ⟨H, hs, fun u v ↦ ?_⟩
  rw [hd, norm_add_sq (𝕜 := ℝ)]
  simp [Complex.inner]

-- The form also supplies a complex inner product space structure with the existing real tensor
-- norm and the standard action of ℂ on the first tensor factor; no new global instance is needed.
example : Nonempty (InnerProductSpace ℂ EC) := by
  obtain ⟨H, ⟨-, hs, hd⟩, -⟩ := existsUnique_complexification_hermitian (E := E)
  let n : NormedSpace ℂ EC := { (inferInstance : Module ℂ EC) with
    norm_smul_le := fun c x ↦ by
      have he : H (c • x) (c • x) = (conj c * c) * H x x := by
        simp [mul_assoc, mul_left_comm]
      rw [hd, hd, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq,
        ← Complex.ofReal_mul, Complex.ofReal_inj] at he
      exact ((sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp
        (he.trans (mul_pow _ _ 2).symm)).le }
  exact ⟨{ n with
    inner := fun x y ↦ H x y
    norm_sq_eq_re_inner := fun x ↦ by rw [hd]; rfl
    conj_inner_symm := fun x y ↦ hs.eq y x
    add_left := fun x y z ↦ by simp
    smul_left := fun x y c ↦ by simp }⟩

end MathlibExtTest.LinearAlgebra.SesquilinearForm.Complexification
