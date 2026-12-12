/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.LinearAlgebra.TensorProduct.FunctionEvaluation
public import Mathlib.RingTheory.Localization.BaseChange

/-!
# Tensor evaluation with localization coefficients

When the coefficient algebra is a localization of the scalar base, every tensor is a
single fraction in the localized algebra of functions. Its evaluation has the same
denominator at every point. Over a domain with nonzero denominators these evaluations
jointly detect tensors.
-/

@[expose] public section

noncomputable section

open scoped TensorProduct

namespace Subalgebra

variable {R X A : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]
  (S : Subalgebra R (X → R)) (D : Submonoid R) [IsLocalization D A]

/-- Evaluation of a numerator tensor an inverse denominator gives the pointwise fraction. -/
theorem tensorEvalPi_tmul_mk'_one (s : S) (d : D) (x : X) :
    S.tensorEvalPi A (s ⊗ₜ[R] IsLocalization.mk' A 1 d) x =
      IsLocalization.mk' A (s.val x) d := by
  rw [tensorEvalPi_apply, tensorEval_tmul, Algebra.smul_def,
    IsLocalization.mul_mk'_eq_mk'_of_mul, mul_one]

/-- Every tensor with localization coefficients is a numerator function tensored with the
inverse of one denominator. -/
theorem exists_tmul_mk'_one (z : S ⊗[R] A) :
    ∃ (s : S) (d : D), s ⊗ₜ[R] IsLocalization.mk' A 1 d = z := by
  obtain ⟨s, e, he⟩ := IsLocalization.exists_mk'_eq (Algebra.algebraMapSubmonoid S D) z
  obtain ⟨d, hd, hde⟩ := e.property
  have h : (⟨algebraMap R S d, Algebra.mem_algebraMapSubmonoid_of_mem (⟨d, hd⟩ : D)⟩ :
      Algebra.algebraMapSubmonoid S D) = e := Subtype.ext hde
  refine ⟨s, ⟨d, hd⟩, ?_⟩
  rw [IsLocalization.tmul_mk' A D, map_one, one_mul, h, he]

/-- The range of simultaneous evaluation with localization coefficients consists exactly
of the pointwise fractions with numerator in `S` and a single denominator from `D`. -/
theorem mem_tensorEvalPi_range_iff_exists_denominator (f : X → A) :
    f ∈ (S.tensorEvalPi A).range ↔
      ∃ (s : S) (d : D), ∀ x, f x = IsLocalization.mk' A (s.val x) d := by
  rw [AlgHom.mem_range]
  constructor
  · rintro ⟨z, rfl⟩
    obtain ⟨s, d, rfl⟩ := S.exists_tmul_mk'_one D z
    exact ⟨s, d, S.tensorEvalPi_tmul_mk'_one D s d⟩
  · rintro ⟨s, d, hd⟩
    exact ⟨s ⊗ₜ[R] IsLocalization.mk' A 1 d, funext fun x ↦
      (S.tensorEvalPi_tmul_mk'_one D s d x).trans (hd x).symm⟩

/-- Over a domain, localization at nonzero denominators preserves joint detection
by simultaneous tensor evaluation. -/
theorem tensorEvalPi_injective_of_isLocalization [IsDomain R] (hD : (0 : R) ∉ D) :
    Function.Injective (S.tensorEvalPi A) := by
  intro z w hzw
  obtain ⟨s, d, rfl⟩ := S.exists_tmul_mk'_one D z
  obtain ⟨t, e, rfl⟩ := S.exists_tmul_mk'_one D w
  rw [IsLocalization.tmul_mk' A D, IsLocalization.tmul_mk' A D, map_one, one_mul, one_mul]
  apply IsLocalization.mk'_eq_iff_eq'.mpr
  apply congrArg (algebraMap S (S ⊗[R] A))
  apply Subtype.ext
  funext x
  change s.val x * (e : R) = t.val x * (d : R)
  have hx := congrFun hzw x
  rw [S.tensorEvalPi_tmul_mk'_one D, S.tensorEvalPi_tmul_mk'_one D] at hx
  exact (IsLocalization.injectiveₛ A fun r hr ↦
    isRegular_iff_ne_zero.mpr fun hzero ↦ hD (hzero ▸ hr))
    (IsLocalization.mk'_eq_iff_eq'.mp hx)

end Subalgebra
