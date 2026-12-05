/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Algebraic curvature tensors and sectional curvature

An *algebraic curvature tensor* on a real inner product space `V` is a 4-linear form
`R : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ` with the symmetries of the Riemann curvature tensor of a
Riemannian metric at a point: it is antisymmetric in its first two and in its last two arguments,
symmetric under exchange of the two pairs, and satisfies the first Bianchi identity.

The convention is that of `Manifold.riemannCurvature` lowered with the metric:
`R v w x y = ⟪R(v, w) x, y⟫` for the curvature endomorphism `R(v, w)`, so that `R v w w v` is the
numerator of the sectional curvature and the round unit sphere has constant sectional curvature
`1`.

This file studies such tensors as pure linear algebra.

* The sectional curvature of `R` on a pair of linearly independent vectors `v, w` is
  `R v w w v / (‖v‖² ‖w‖² - ⟪v, w⟫²)`; the denominator is positive exactly for independent pairs.
* An algebraic curvature tensor is determined by its sectional curvatures.
* The Ricci and scalar contractions of `R` in a finite orthonormal basis do not depend on the
  basis. In such a basis `b`, the diagonal Ricci entry `Ric(bᵢ, bᵢ)` is the sum of the sectional
  curvatures `K(bᵢ, bₖ)` over `k ≠ i`, and the scalar contraction is the sum of `K(bⱼ, bₖ)` over
  all ordered pairs of distinct indices.
* The tensor `c (⟪v, y⟫ ⟪w, x⟫ - ⟪v, x⟫ ⟪w, y⟫)` is the only algebraic curvature tensor all of
  whose sectional curvatures on linearly independent pairs equal `c`; its Ricci contraction is
  `(n - 1) c ⟪·, ·⟫` and its scalar contraction `n (n - 1) c`, where `n` is the dimension.

## Main definitions

* `IsAlgebraicCurvatureTensor`: the symmetries of a curvature tensor, preserved by sums and scalar
  multiples (`IsAlgebraicCurvatureTensor.add`, `IsAlgebraicCurvatureTensor.smul`).
* `AlgebraicCurvatureTensor.wedgeNormSq`: `‖v‖² ‖w‖² - ⟪v, w⟫²`, the squared area of the
  parallelogram spanned by `v` and `w`.
* `AlgebraicCurvatureTensor.sectionalCurvature`, `AlgebraicCurvatureTensor.ricciContraction`,
  `AlgebraicCurvatureTensor.scalarContraction`: sectional curvature and the Ricci and scalar
  contractions in an orthonormal basis.
* `AlgebraicCurvatureTensor.constantCurvature`: the tensor of constant sectional curvature `c`.

## Main results

* `AlgebraicCurvatureTensor.wedgeNormSq_pos_iff`: `wedgeNormSq v w > 0` exactly when `v` and `w`
  are linearly independent.
* `IsAlgebraicCurvatureTensor.ext_of_sectionalCurvature`: sectional curvatures determine an
  algebraic curvature tensor.
* `AlgebraicCurvatureTensor.ricciContraction_eq_ricciContraction`: the Ricci contraction does not
  depend on the orthonormal basis.
* `IsAlgebraicCurvatureTensor.ricciContraction_self_eq_sum_sectionalCurvature`,
  `IsAlgebraicCurvatureTensor.scalarContraction_eq_sum_sectionalCurvature`: in a finite
  orthonormal basis `b`, `Ric(bᵢ, bᵢ)` is the sum of `K(bᵢ, bₖ)` over `k ≠ i`, and the scalar
  contraction is the sum of `K(bⱼ, bₖ)` over all ordered pairs of distinct indices.
* `IsAlgebraicCurvatureTensor.sectionalCurvature_eq_const_iff`: constant sectional curvature `c`
  characterises `constantCurvature c`, with `ricciContraction_constantCurvature` and
  `scalarContraction_constantCurvature` computing its contractions.

## References

* J. M. Lee, *Introduction to Riemannian Manifolds*, 2nd ed., Propositions 8.31 and 8.32 and the
  algebraic part of Proposition 8.36, stated for algebraic curvature tensors on a real inner
  product space (Proposition 8.31 without the finite-dimensionality assumption).
* Adapted from a Lean formalization by Tsutomu Okano (toskua).
-/

@[expose] public section

open scoped InnerProductSpace RealInnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- **Algebraic curvature tensors.** A 4-linear form `R` on a real inner product space `V` is an
algebraic curvature tensor if `R v w x y = -R w v x y`, `R v w x y = -R v w y x`,
`R v w x y = R x y v w` and `R v w x y + R w x v y + R x v w y = 0` for all `v, w, x, y`. -/
structure IsAlgebraicCurvatureTensor (R : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) : Prop where
  /-- Antisymmetry in the first two arguments. -/
  antisymm_left : ∀ v w x y, R v w x y = -R w v x y
  /-- Antisymmetry in the last two arguments. -/
  antisymm_right : ∀ v w x y, R v w x y = -R v w y x
  /-- Symmetry under exchange of the two pairs of arguments. -/
  pair_symm : ∀ v w x y, R v w x y = R x y v w
  /-- The first Bianchi identity. -/
  bianchi : ∀ v w x y, R v w x y + R w x v y + R x v w y = 0

namespace AlgebraicCurvatureTensor

/-- The squared area `‖v‖² ‖w‖² - ⟪v, w⟫²` of the parallelogram spanned by `v` and `w`. -/
noncomputable def wedgeNormSq (v w : V) : ℝ := ‖v‖ ^ 2 * ‖w‖ ^ 2 - ⟪v, w⟫ ^ 2

/-- **The squared area is nonnegative.** For all vectors `v` and `w` of a real inner product
space, `0 ≤ ‖v‖² ‖w‖² - ⟪v, w⟫²` (the Cauchy–Schwarz inequality). -/
theorem wedgeNormSq_nonneg (v w : V) : 0 ≤ wedgeNormSq v w := by
  have h := abs_real_inner_le_norm v w
  have h2 : ⟪v, w⟫ ^ 2 ≤ (‖v‖ * ‖w‖) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) h 2
  unfold wedgeNormSq
  nlinarith [h2]

/-- **The squared area vanishes exactly on dependent pairs.** For vectors `v` and `w` of a real
inner product space, `‖v‖² ‖w‖² - ⟪v, w⟫² = 0` if and only if `v` and `w` are linearly
dependent. -/
theorem wedgeNormSq_eq_zero_iff {v w : V} :
    wedgeNormSq v w = 0 ↔ ¬ LinearIndependent ℝ ![v, w] := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp only [wedgeNormSq, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      zero_mul, inner_zero_left, sub_self, true_iff]
    exact fun h ↦ h.ne_zero 0 rfl
  rw [LinearIndependent.pair_iff' hv]
  push Not
  have key := (norm_inner_eq_norm_tfae ℝ v w).out 1 3
  rw [Real.norm_eq_abs, or_iff_right hv] at key
  constructor
  · intro h
    have habs : |⟪v, w⟫| ^ 2 = (‖v‖ * ‖w‖) ^ 2 := by
      rw [sq_abs]
      unfold wedgeNormSq at h
      linarith
    obtain ⟨r, hr⟩ := key.mp ((pow_left_inj₀ (abs_nonneg _) (by positivity) two_ne_zero).mp habs)
    exact ⟨r, hr.symm⟩
  · rintro ⟨a, rfl⟩
    simp only [wedgeNormSq, norm_smul, real_inner_smul_right, real_inner_self_eq_norm_sq,
      Real.norm_eq_abs, mul_pow, sq_abs]
    ring

/-- **The squared area is positive exactly on independent pairs.** For vectors `v` and `w` of a
real inner product space, `0 < ‖v‖² ‖w‖² - ⟪v, w⟫²` if and only if `v` and `w` are linearly
independent. -/
theorem wedgeNormSq_pos_iff {v w : V} : 0 < wedgeNormSq v w ↔ LinearIndependent ℝ ![v, w] := by
  rw [lt_iff_le_and_ne, ne_comm, Ne, wedgeNormSq_eq_zero_iff, not_not]
  exact and_iff_right (wedgeNormSq_nonneg v w)

/-- **The squared area of an orthonormal pair is `1`.** If `‖v‖ = ‖w‖ = 1` and `⟪v, w⟫ = 0`, then
`‖v‖² ‖w‖² - ⟪v, w⟫² = 1`. -/
theorem wedgeNormSq_of_orthonormal {v w : V} (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) (hvw : ⟪v, w⟫ = 0) :
    wedgeNormSq v w = 1 := by
  simp [wedgeNormSq, hv, hw, hvw]

/-- The sectional curvature of a 4-linear form `R` on the pair `v, w`:
`R v w w v / (‖v‖² ‖w‖² - ⟪v, w⟫²)`. It is meaningful for linearly independent `v, w`, where the
denominator is positive (`wedgeNormSq_pos_iff`); it is `0` for dependent pairs. -/
noncomputable def sectionalCurvature (R : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (v w : V) : ℝ :=
  R v w w v / wedgeNormSq v w

/-- **Sectional curvature of an orthonormal pair.** If `‖v‖ = ‖w‖ = 1` and `⟪v, w⟫ = 0`, the
sectional curvature of a 4-linear form `R` on `v, w` is `R v w w v`. -/
theorem sectionalCurvature_of_orthonormal (R : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) {v w : V}
    (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) (hvw : ⟪v, w⟫ = 0) :
    sectionalCurvature R v w = R v w w v := by
  rw [sectionalCurvature, wedgeNormSq_of_orthonormal hv hw hvw, div_one]

variable {ι : Type*} [Fintype ι]

/-- The Ricci contraction `∑ₖ R (b k) v w (b k)` of a 4-linear form `R` with respect to an
orthonormal basis `b`; it does not depend on `b`
(`AlgebraicCurvatureTensor.ricciContraction_eq_ricciContraction`). -/
noncomputable def ricciContraction (R : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (b : OrthonormalBasis ι ℝ V) (v w : V) : ℝ :=
  ∑ k, R (b k) v w (b k)

/-- The scalar contraction `∑ⱼ ricciContraction R b (b j) (b j)` of a 4-linear form `R` with
respect to an orthonormal basis `b`; it does not depend on `b`
(`AlgebraicCurvatureTensor.scalarContraction_eq_scalarContraction`). -/
noncomputable def scalarContraction (R : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (b : OrthonormalBasis ι ℝ V) : ℝ :=
  ∑ j, ricciContraction R b (b j) (b j)

/-- The diagonal sum of a bilinear form over an orthonormal basis does not depend on the basis. -/
private theorem sum_apply_self_eq {ι' : Type*} [Fintype ι'] (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (b : OrthonormalBasis ι ℝ V) (b' : OrthonormalBasis ι' ℝ V) :
    ∑ k, B (b k) (b k) = ∑ k, B (b' k) (b' k) := by
  classical
  have hexp : ∀ x y : V, B x y = ∑ j, ∑ l, ⟪b' j, x⟫ * ⟪b' l, y⟫ * B (b' j) (b' l) := by
    intro x y
    conv_lhs => rw [← b'.sum_repr' x, ← b'.sum_repr' y]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    ring
  calc ∑ k, B (b k) (b k)
      = ∑ k, ∑ j, ∑ l, ⟪b' j, b k⟫ * ⟪b' l, b k⟫ * B (b' j) (b' l) :=
        Finset.sum_congr rfl fun k _ ↦ hexp _ _
    _ = ∑ j, ∑ l, (∑ k, ⟪b' j, b k⟫ * ⟪b k, b' l⟫) * B (b' j) (b' l) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [real_inner_comm (b k) (b' l)]
    _ = ∑ j, ∑ l, ⟪b' j, b' l⟫ * B (b' j) (b' l) := by
        simp_rw [b.sum_inner_mul_inner]
    _ = ∑ k, B (b' k) (b' k) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp_rw [b'.inner_eq_ite, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
          ite_true]

/-- **The Ricci contraction does not depend on the basis.** For a 4-linear form `R` on a real
inner product space and any two orthonormal bases `b` and `b'`,
`ricciContraction R b v w = ricciContraction R b' v w` for all `v` and `w`. -/
theorem ricciContraction_eq_ricciContraction {ι' : Type*} [Fintype ι']
    (R : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (b : OrthonormalBasis ι ℝ V)
    (b' : OrthonormalBasis ι' ℝ V) (v w : V) :
    ricciContraction R b v w = ricciContraction R b' v w :=
  sum_apply_self_eq ((R.flip v).flip w) b b'

/-- **The scalar contraction does not depend on the basis.** For a 4-linear form `R` on a real
inner product space and any two orthonormal bases `b` and `b'`,
`scalarContraction R b = scalarContraction R b'`. -/
theorem scalarContraction_eq_scalarContraction {ι' : Type*} [Fintype ι']
    (R : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (b : OrthonormalBasis ι ℝ V)
    (b' : OrthonormalBasis ι' ℝ V) :
    scalarContraction R b = scalarContraction R b' := by
  unfold scalarContraction
  simp_rw [ricciContraction_eq_ricciContraction R b b']
  unfold ricciContraction
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ ↦
    sum_apply_self_eq ((R (b' k)).compr₂ (LinearMap.applyₗ (b' k))) b b'

/-- The constant-curvature tensor `c (⟪v, y⟫ ⟪w, x⟫ - ⟪v, x⟫ ⟪w, y⟫)` on a real inner product
space: the algebraic curvature tensor all of whose sectional curvatures on linearly independent
pairs equal `c`. -/
noncomputable def constantCurvature (c : ℝ) : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ
    (fun v w ↦ LinearMap.mk₂ ℝ (fun x y ↦ c * (⟪v, y⟫ * ⟪w, x⟫ - ⟪v, x⟫ * ⟪w, y⟫))
      (fun x₁ x₂ y ↦ by simp only [inner_add_right]; ring)
      (fun a x y ↦ by simp only [real_inner_smul_right, smul_eq_mul]; ring)
      (fun x y₁ y₂ ↦ by simp only [inner_add_right]; ring)
      (fun a x y ↦ by simp only [real_inner_smul_right, smul_eq_mul]; ring))
    (fun v₁ v₂ w ↦ by
      ext x y
      simp only [LinearMap.mk₂_apply, LinearMap.add_apply, inner_add_left]
      ring)
    (fun a v w ↦ by
      ext x y
      simp only [LinearMap.mk₂_apply, LinearMap.smul_apply, real_inner_smul_left, smul_eq_mul]
      ring)
    (fun v w₁ w₂ ↦ by
      ext x y
      simp only [LinearMap.mk₂_apply, LinearMap.add_apply, inner_add_left]
      ring)
    (fun a v w ↦ by
      ext x y
      simp only [LinearMap.mk₂_apply, LinearMap.smul_apply, real_inner_smul_left, smul_eq_mul]
      ring)

/-- The value of `constantCurvature c` on `v, w, x, y` is
`c (⟪v, y⟫ ⟪w, x⟫ - ⟪v, x⟫ ⟪w, y⟫)`. -/
@[simp]
theorem constantCurvature_apply (c : ℝ) (v w x y : V) :
    constantCurvature c v w x y = c * (⟪v, y⟫ * ⟪w, x⟫ - ⟪v, x⟫ * ⟪w, y⟫) :=
  rfl

/-- **The constant-curvature tensor is an algebraic curvature tensor.** For every real number `c`,
the 4-linear form `c (⟪v, y⟫ ⟪w, x⟫ - ⟪v, x⟫ ⟪w, y⟫)` on a real inner product space has the
symmetries of an algebraic curvature tensor. -/
theorem isAlgebraicCurvatureTensor_constantCurvature (c : ℝ) :
    IsAlgebraicCurvatureTensor (constantCurvature (V := V) c) where
  antisymm_left v w x y := by simp only [constantCurvature_apply]; ring
  antisymm_right v w x y := by simp only [constantCurvature_apply]; ring
  pair_symm v w x y := by
    simp only [constantCurvature_apply]
    rw [real_inner_comm x w, real_inner_comm y v, real_inner_comm x v, real_inner_comm y w]
    ring
  bianchi v w x y := by
    simp only [constantCurvature_apply]
    rw [real_inner_comm x v, real_inner_comm w v, real_inner_comm x w]
    ring

/-- **The constant-curvature tensor has constant sectional curvature.** For linearly independent
vectors `v` and `w` of a real inner product space and every real number `c`, the sectional
curvature of `constantCurvature c` on `v, w` is `c`. -/
theorem sectionalCurvature_constantCurvature (c : ℝ) {v w : V}
    (h : LinearIndependent ℝ ![v, w]) : sectionalCurvature (constantCurvature c) v w = c := by
  have hpos := wedgeNormSq_pos_iff.mpr h
  rw [sectionalCurvature, div_eq_iff hpos.ne', constantCurvature_apply, wedgeNormSq,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_comm w v]
  ring

/-- **Ricci contraction of the constant-curvature tensor.** Let `V` be a real inner product space
of finite dimension `n` with an orthonormal basis `b`. For every real number `c` and all vectors
`v` and `w`, `ricciContraction (constantCurvature c) b v w = (n - 1) c ⟪v, w⟫`. -/
theorem ricciContraction_constantCurvature (c : ℝ) (b : OrthonormalBasis ι ℝ V) (v w : V) :
    ricciContraction (constantCurvature c) b v w = ((Module.finrank ℝ V : ℝ) - 1) * c * ⟪v, w⟫ := by
  have h1 : ∀ k, ⟪b k, b k⟫ = 1 := fun k ↦ by
    rw [real_inner_self_eq_norm_sq, b.orthonormal.1 k, one_pow]
  have hp : ∑ k, ⟪b k, w⟫ * ⟪v, b k⟫ = ⟪v, w⟫ := by
    rw [← b.sum_inner_mul_inner v w]
    exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
  have hn : (Module.finrank ℝ V : ℝ) = Fintype.card ι := by
    rw [Module.finrank_eq_card_basis b.toBasis]
  unfold ricciContraction
  simp only [constantCurvature_apply, h1, one_mul]
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, hp, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, hn]
  ring

/-- **Scalar contraction of the constant-curvature tensor.** Let `V` be a real inner product space
of finite dimension `n` with an orthonormal basis `b`. For every real number `c`,
`scalarContraction (constantCurvature c) b = n (n - 1) c`. -/
theorem scalarContraction_constantCurvature (c : ℝ) (b : OrthonormalBasis ι ℝ V) :
    scalarContraction (constantCurvature c) b =
      (Module.finrank ℝ V : ℝ) * ((Module.finrank ℝ V : ℝ) - 1) * c := by
  have h1 : ∀ k, ⟪b k, b k⟫ = 1 := fun k ↦ by
    rw [real_inner_self_eq_norm_sq, b.orthonormal.1 k, one_pow]
  have hn : (Module.finrank ℝ V : ℝ) = Fintype.card ι := by
    rw [Module.finrank_eq_card_basis b.toBasis]
  unfold scalarContraction
  simp only [ricciContraction_constantCurvature, h1, mul_one]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← hn]
  ring

end AlgebraicCurvatureTensor

namespace IsAlgebraicCurvatureTensor

open AlgebraicCurvatureTensor

variable {R R₁ R₂ : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ}

/-- **Sums of algebraic curvature tensors.** If `R₁` and `R₂` are algebraic curvature tensors on
a real inner product space, so is `R₁ + R₂`. -/
protected theorem add (h₁ : IsAlgebraicCurvatureTensor R₁) (h₂ : IsAlgebraicCurvatureTensor R₂) :
    IsAlgebraicCurvatureTensor (R₁ + R₂) where
  antisymm_left v w x y := by
    simp only [LinearMap.add_apply]
    rw [h₁.antisymm_left v w, h₂.antisymm_left v w]
    ring
  antisymm_right v w x y := by
    simp only [LinearMap.add_apply]
    rw [h₁.antisymm_right v w x, h₂.antisymm_right v w x]
    ring
  pair_symm v w x y := by
    simp only [LinearMap.add_apply]
    rw [h₁.pair_symm v w, h₂.pair_symm v w]
  bianchi v w x y := by
    simp only [LinearMap.add_apply]
    linarith [h₁.bianchi v w x y, h₂.bianchi v w x y]

/-- **Scalar multiples of algebraic curvature tensors.** If `R` is an algebraic curvature tensor
on a real inner product space and `c` a real number, then `c • R` is an algebraic curvature
tensor. -/
protected theorem smul (hR : IsAlgebraicCurvatureTensor R) (c : ℝ) :
    IsAlgebraicCurvatureTensor (c • R) where
  antisymm_left v w x y := by
    simp only [LinearMap.smul_apply, smul_eq_mul]
    rw [hR.antisymm_left v w]
    ring
  antisymm_right v w x y := by
    simp only [LinearMap.smul_apply, smul_eq_mul]
    rw [hR.antisymm_right v w x]
    ring
  pair_symm v w x y := by
    simp only [LinearMap.smul_apply, smul_eq_mul]
    rw [hR.pair_symm v w]
  bianchi v w x y := by
    simp only [LinearMap.smul_apply, smul_eq_mul]
    linear_combination c * hR.bianchi v w x y

/-- An algebraic curvature tensor vanishes when its first two arguments are equal. -/
theorem apply_self_left (hR : IsAlgebraicCurvatureTensor R) (v x y : V) : R v v x y = 0 := by
  linarith [hR.antisymm_left v v x y]

/-- **Dependent pairs have vanishing curvature numerator.** If `R` is an algebraic curvature
tensor and `v`, `w` are linearly dependent, then `R v w w v = 0`. -/
theorem apply_eq_zero_of_not_linearIndependent (hR : IsAlgebraicCurvatureTensor R) {v w : V}
    (h : ¬ LinearIndependent ℝ ![v, w]) : R v w w v = 0 := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  rw [LinearIndependent.pair_iff' hv] at h
  push Not at h
  obtain ⟨a, rfl⟩ := h
  simp [hR.apply_self_left]

omit [InnerProductSpace ℝ V] in
/-- The polarisation argument: a function of four vectors that is additive in each argument, has
the symmetries of an algebraic curvature tensor and vanishes on all `(v, w, w, v)` vanishes. -/
private theorem eq_zero_of_polarization (D : V → V → V → V → ℝ)
    (add₁ : ∀ a b x y z, D (a + b) x y z = D a x y z + D b x y z)
    (add₂ : ∀ a b x y z, D x (a + b) y z = D x a y z + D x b y z)
    (add₃ : ∀ a b x y z, D x y (a + b) z = D x y a z + D x y b z)
    (add₄ : ∀ a b x y z, D x y z (a + b) = D x y z a + D x y z b)
    (anti_l : ∀ v w x y, D v w x y = -D w v x y) (anti_r : ∀ v w x y, D v w x y = -D v w y x)
    (pair : ∀ v w x y, D v w x y = D x y v w)
    (bianchi : ∀ v w x y, D v w x y + D w x v y + D x v w y = 0)
    (h : ∀ v w, D v w w v = 0) (v w x u : V) : D v w x u = 0 := by
  -- The curvature numerator polarises to `D v x x w = 0`.
  have step1 : ∀ v x w, D v x x w = 0 := by
    intro v x w
    have hz := h (v + w) x
    rw [add₁, add₄, add₄, h v x, h w x] at hz
    have hpair : D w x x v = D v x x w := by
      rw [pair w x x v, anti_l x v, anti_r v x w x, neg_neg]
    linarith
  -- Hence `D` is antisymmetric in its middle two arguments.
  have step2 : ∀ v x u w, D v x u w = -D v u x w := by
    intro v x u w
    have hz := step1 v (x + u) w
    rw [add₂, add₃, add₃, step1 v x w, step1 v u w] at hz
    linarith
  -- With the Bianchi identity, `3 D v w x u = 0`.
  have hb := bianchi v w x u
  have e₂ : D w x v u = D v w x u := by rw [step2 w x v u, anti_l w v, neg_neg]
  have e₃ : D x v w u = D v w x u := by rw [step2 x v w u, anti_l x w, neg_neg, e₂]
  linarith

/-- **An algebraic curvature tensor with vanishing curvature numerators is zero.** If `R` is an
algebraic curvature tensor on a real inner product space and `R v w w v = 0` for all `v` and `w`,
then `R = 0`. -/
theorem eq_zero_of_forall_apply_eq_zero (hR : IsAlgebraicCurvatureTensor R)
    (h : ∀ v w, R v w w v = 0) : R = 0 :=
  LinearMap.ext fun v ↦ LinearMap.ext fun w ↦ LinearMap.ext fun x ↦ LinearMap.ext fun u ↦
    eq_zero_of_polarization (fun v w x y ↦ R v w x y) (by simp) (by simp) (by simp) (by simp)
      hR.antisymm_left hR.antisymm_right hR.pair_symm hR.bianchi h v w x u

/-- **Sectional curvatures determine an algebraic curvature tensor.** Let `R₁` and `R₂` be
algebraic curvature tensors on a real inner product space. If their sectional curvatures agree on
every pair of linearly independent vectors, then `R₁ = R₂`. -/
theorem ext_of_sectionalCurvature (h₁ : IsAlgebraicCurvatureTensor R₁)
    (h₂ : IsAlgebraicCurvatureTensor R₂)
    (h : ∀ v w, LinearIndependent ℝ ![v, w] →
      sectionalCurvature R₁ v w = sectionalCurvature R₂ v w) : R₁ = R₂ := by
  have hdiag : ∀ v w, R₁ v w w v - R₂ v w w v = 0 := by
    intro v w
    by_cases hvw : LinearIndependent ℝ ![v, w]
    · have hvw' := h v w hvw
      rw [sectionalCurvature, sectionalCurvature,
        div_left_inj₀ (wedgeNormSq_pos_iff.mpr hvw).ne'] at hvw'
      rw [hvw', sub_self]
    · rw [h₁.apply_eq_zero_of_not_linearIndependent hvw,
        h₂.apply_eq_zero_of_not_linearIndependent hvw, sub_self]
  refine LinearMap.ext fun v ↦ LinearMap.ext fun w ↦ LinearMap.ext fun x ↦ LinearMap.ext fun u ↦
    sub_eq_zero.mp ?_
  refine eq_zero_of_polarization (fun v w x y ↦ R₁ v w x y - R₂ v w x y)
    (fun _ _ _ _ _ ↦ by simp only [map_add, LinearMap.add_apply]; ring)
    (fun _ _ _ _ _ ↦ by simp only [map_add, LinearMap.add_apply]; ring)
    (fun _ _ _ _ _ ↦ by simp only [map_add, LinearMap.add_apply]; ring)
    (fun _ _ _ _ _ ↦ by simp only [map_add]; ring)
    (fun a b c d ↦ by rw [h₁.antisymm_left a b, h₂.antisymm_left a b]; ring)
    (fun a b c d ↦ by rw [h₁.antisymm_right a b c, h₂.antisymm_right a b c]; ring)
    (fun a b c d ↦ by rw [h₁.pair_symm a b, h₂.pair_symm a b])
    (fun a b c d ↦ by linarith [h₁.bianchi a b c d, h₂.bianchi a b c d]) hdiag v w x u

variable {ι : Type*} [Fintype ι]

/-- **The Ricci contraction is symmetric.** If `R` is an algebraic curvature tensor and `b` an
orthonormal basis, then `ricciContraction R b v w = ricciContraction R b w v` for all `v` and
`w`. -/
theorem ricciContraction_comm (hR : IsAlgebraicCurvatureTensor R) (b : OrthonormalBasis ι ℝ V)
    (v w : V) :
    ricciContraction R b v w = ricciContraction R b w v := by
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have e₁ := hR.pair_symm (b k) v w (b k)
  have e₂ := hR.antisymm_left w (b k) (b k) v
  have e₃ := hR.antisymm_right (b k) w (b k) v
  linarith

/-- **Ricci curvature as a sum of sectional curvatures.** Let `R` be an algebraic curvature tensor
on a real inner product space with an orthonormal basis `b`. For every index `i`,
`ricciContraction R b (b i) (b i)` is the sum, over the indices `k ≠ i`, of the sectional
curvatures of `R` on the pairs `b i, b k`. -/
theorem ricciContraction_self_eq_sum_sectionalCurvature [DecidableEq ι]
    (hR : IsAlgebraicCurvatureTensor R) (b : OrthonormalBasis ι ℝ V) (i : ι) :
    ricciContraction R b (b i) (b i) =
      ∑ k ∈ Finset.univ.erase i, sectionalCurvature R (b i) (b k) := by
  unfold ricciContraction
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hR.apply_self_left, zero_add]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [sectionalCurvature_of_orthonormal R (b.orthonormal.1 i) (b.orthonormal.1 k)
    (b.orthonormal.2 (Finset.ne_of_mem_erase hk).symm), hR.pair_symm (b k)]

/-- **Scalar curvature as a sum of sectional curvatures.** Let `R` be an algebraic curvature
tensor on a real inner product space with an orthonormal basis `b`. Then `scalarContraction R b` is
the sum, over all ordered pairs of distinct indices `j ≠ k`, of the sectional curvatures of `R` on
the pairs `b j, b k`. -/
theorem scalarContraction_eq_sum_sectionalCurvature [DecidableEq ι]
    (hR : IsAlgebraicCurvatureTensor R) (b : OrthonormalBasis ι ℝ V) :
    scalarContraction R b =
      ∑ j, ∑ k ∈ Finset.univ.erase j, sectionalCurvature R (b j) (b k) :=
  Finset.sum_congr rfl fun j _ ↦ hR.ricciContraction_self_eq_sum_sectionalCurvature b j

/-- **Constant sectional curvature characterises the constant-curvature tensor.** Let `R` be an
algebraic curvature tensor on a real inner product space and `c` a real number. All sectional
curvatures of `R` on linearly independent pairs equal `c` if and only if `R` is
`constantCurvature c`, that is, `R v w x y = c (⟪v, y⟫ ⟪w, x⟫ - ⟪v, x⟫ ⟪w, y⟫)`. -/
theorem sectionalCurvature_eq_const_iff (hR : IsAlgebraicCurvatureTensor R) (c : ℝ) :
    (∀ v w, LinearIndependent ℝ ![v, w] → sectionalCurvature R v w = c) ↔
      R = constantCurvature c := by
  refine ⟨fun hsec ↦ hR.ext_of_sectionalCurvature
    (isAlgebraicCurvatureTensor_constantCurvature c) fun v w h ↦ ?_, ?_⟩
  · rw [hsec v w h, sectionalCurvature_constantCurvature c h]
  · rintro rfl v w h
    exact sectionalCurvature_constantCurvature c h

/-- **Ricci curvature in constant sectional curvature.** Let `R` be an algebraic curvature tensor
on a real inner product space of finite dimension `n` with an orthonormal basis `b`. If all
sectional curvatures of `R` on linearly independent pairs equal `c`, then
`ricciContraction R b v w = (n - 1) c ⟪v, w⟫` for all `v` and `w`. -/
theorem ricciContraction_of_sectionalCurvature_eq_const (hR : IsAlgebraicCurvatureTensor R) {c : ℝ}
    (hsec : ∀ v w, LinearIndependent ℝ ![v, w] → sectionalCurvature R v w = c)
    (b : OrthonormalBasis ι ℝ V) (v w : V) :
    ricciContraction R b v w = ((Module.finrank ℝ V : ℝ) - 1) * c * ⟪v, w⟫ := by
  rw [(hR.sectionalCurvature_eq_const_iff c).mp hsec, ricciContraction_constantCurvature]

/-- **Scalar curvature in constant sectional curvature.** Let `R` be an algebraic curvature
tensor on a real inner product space of finite dimension `n` with an orthonormal basis `b`. If all
sectional curvatures of `R` on linearly independent pairs equal `c`, then
`scalarContraction R b = n (n - 1) c`. -/
theorem scalarContraction_of_sectionalCurvature_eq_const (hR : IsAlgebraicCurvatureTensor R)
    {c : ℝ} (hsec : ∀ v w, LinearIndependent ℝ ![v, w] → sectionalCurvature R v w = c)
    (b : OrthonormalBasis ι ℝ V) :
    scalarContraction R b = (Module.finrank ℝ V : ℝ) * ((Module.finrank ℝ V : ℝ) - 1) * c := by
  rw [(hR.sectionalCurvature_eq_const_iff c).mp hsec, scalarContraction_constantCurvature]

end IsAlgebraicCurvatureTensor
