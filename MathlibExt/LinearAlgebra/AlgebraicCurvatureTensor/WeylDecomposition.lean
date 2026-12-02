/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.AlgebraicCurvatureTensor

/-!
# The Kulkarni–Nomizu product and the Weyl–Schouten decomposition

Let `V` be a real inner product space with inner product `g = innerₗ V`. The Kulkarni–Nomizu product
of two bilinear forms `h` and `k` is the 4-linear form
`(h ⊙ k) v w x y = h v y k w x + h w x k v y - h v x k w y - h w y k v x`, written here with the
convention `R v w x y = ⟪R(v, w) x, y⟫` of `IsAlgebraicCurvatureTensor`. It is commutative and, for
symmetric `h` and `k`, an algebraic curvature tensor; the constant-curvature tensor is
`constantCurvature c = (c / 2) • g ⊙ g`.

In an orthonormal basis `b` of a space of dimension `n`, the Ricci contraction of `h ⊙ g` is
`(n - 2) h + (tr h) g`. For a 4-linear form `R` with Ricci form `Ric` and scalar contraction `S`
in `b`, the Schouten form is `P = (n - 2)⁻¹ (Ric - S / (2 (n - 1)) g)` and the Weyl tensor is
`W = R - P ⊙ g`. For `n ≥ 3` the Weyl tensor is trace-free, `R = W + P ⊙ g`, and this is the only
decomposition of `R` as a trace-free 4-linear form plus `h ⊙ g`. In dimension `3` every trace-free
algebraic curvature tensor vanishes, so `R = P ⊙ g`; in dimension `2` every algebraic curvature
tensor has constant sectional curvature.

## Main definitions

* `AlgebraicCurvatureTensor.kulkarniNomizu h k`: the Kulkarni–Nomizu product.
* `AlgebraicCurvatureTensor.ricciForm R b`, `AlgebraicCurvatureTensor.schouten R b`,
  `AlgebraicCurvatureTensor.weyl R b`: the Ricci form, the Schouten form and the Weyl tensor of a
  4-linear form in an orthonormal basis; none of them depends on the basis
  (`AlgebraicCurvatureTensor.ricciForm_eq_ricciForm`, `schouten_eq_schouten`, `weyl_eq_weyl`), and
  the Schouten form and the Weyl tensor are meaningful only in dimension at least `3`.

## Main results

* `AlgebraicCurvatureTensor.kulkarniNomizu_comm`,
  `AlgebraicCurvatureTensor.isAlgebraicCurvatureTensor_kulkarniNomizu`,
  `AlgebraicCurvatureTensor.constantCurvature_eq_smul_kulkarniNomizu`: basic properties.
* `AlgebraicCurvatureTensor.ricciContraction_kulkarniNomizu_innerₗ`,
  `AlgebraicCurvatureTensor.scalarContraction_kulkarniNomizu_innerₗ`: the contractions of `h ⊙ g`.
* `AlgebraicCurvatureTensor.weyl_add_kulkarniNomizu_schouten`: `R = W + P ⊙ g`;
  `AlgebraicCurvatureTensor.ricciContraction_weyl`: `W` is trace-free for `n ≥ 3`;
  `AlgebraicCurvatureTensor.isAlgebraicCurvatureTensor_weyl`: `W` is algebraic when `R` is;
  `AlgebraicCurvatureTensor.schouten_eq_of_eq_add_kulkarniNomizu`,
  `AlgebraicCurvatureTensor.weyl_eq_of_eq_add_kulkarniNomizu`: uniqueness of the decomposition.
* `IsAlgebraicCurvatureTensor.eq_zero_of_finrank_eq_three`,
  `IsAlgebraicCurvatureTensor.weyl_eq_zero_of_finrank_eq_three`,
  `IsAlgebraicCurvatureTensor.eq_kulkarniNomizu_schouten_of_finrank_eq_three`: dimension three.
* `IsAlgebraicCurvatureTensor.eq_constantCurvature_of_orthonormalBasis_fin_two`,
  `IsAlgebraicCurvatureTensor.eq_smul_kulkarniNomizu_of_orthonormalBasis_fin_two`: dimension two.

## References

* J. M. Lee, *Introduction to Riemannian Manifolds*, 2nd ed., Chapter 7, section "The Weyl
  Tensor": Lemma 7.22 (symmetry, commutativity and the trace of `h ⊙ g`), Proposition 7.24
  (trace-freeness of the Weyl tensor and the decomposition), Corollary 7.25(b), (c) and the
  algebraic content of Corollaries 7.26 and 7.27 (dimension three and dimension two,
  respectively), for algebraic curvature tensors on a real inner product space.
* The statements are adapted from a Lean formalization by Tsutomu Okano (toskua).
-/

@[expose] public section

open scoped InnerProductSpace RealInnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

namespace AlgebraicCurvatureTensor

/-- The **Kulkarni–Nomizu product** of two bilinear forms `h` and `k` on `V`: the 4-linear form
`(v, w, x, y) ↦ h v y * k w x + h w x * k v y - h v x * k w y - h w y * k v x`. -/
noncomputable def kulkarniNomizu (h k : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) :
    V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ
    (fun v w ↦ LinearMap.mk₂ ℝ
      (fun x y ↦ h v y * k w x + h w x * k v y - h v x * k w y - h w y * k v x)
      (fun x₁ x₂ y ↦ by simp only [map_add]; ring)
      (fun a x y ↦ by simp only [map_smul, smul_eq_mul]; ring)
      (fun x y₁ y₂ ↦ by simp only [map_add]; ring)
      (fun a x y ↦ by simp only [map_smul, smul_eq_mul]; ring))
    (fun v₁ v₂ w ↦ by
      ext x y
      simp only [LinearMap.mk₂_apply, LinearMap.add_apply, map_add]
      ring)
    (fun a v w ↦ by
      ext x y
      simp only [LinearMap.mk₂_apply, LinearMap.smul_apply, map_smul, smul_eq_mul]
      ring)
    (fun v w₁ w₂ ↦ by
      ext x y
      simp only [LinearMap.mk₂_apply, LinearMap.add_apply, map_add]
      ring)
    (fun a v w ↦ by
      ext x y
      simp only [LinearMap.mk₂_apply, LinearMap.smul_apply, map_smul, smul_eq_mul]
      ring)

/-- The value of the Kulkarni–Nomizu product `kulkarniNomizu h k` on `v, w, x, y`. -/
@[simp]
theorem kulkarniNomizu_apply (h k : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (v w x y : V) :
    kulkarniNomizu h k v w x y =
      h v y * k w x + h w x * k v y - h v x * k w y - h w y * k v x :=
  rfl

/-- The Kulkarni–Nomizu product is commutative. -/
theorem kulkarniNomizu_comm (h k : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) :
    kulkarniNomizu h k = kulkarniNomizu k h := by
  ext v w x y
  simp only [kulkarniNomizu_apply]
  ring

/-- The Kulkarni–Nomizu product is additive in its first argument. -/
theorem kulkarniNomizu_add_left (h₁ h₂ k : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) :
    kulkarniNomizu (h₁ + h₂) k = kulkarniNomizu h₁ k + kulkarniNomizu h₂ k := by
  ext v w x y
  simp only [kulkarniNomizu_apply, LinearMap.add_apply]
  ring

/-- The Kulkarni–Nomizu product is homogeneous in its first argument. -/
theorem kulkarniNomizu_smul_left (c : ℝ) (h k : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) :
    kulkarniNomizu (c • h) k = c • kulkarniNomizu h k := by
  ext v w x y
  simp only [kulkarniNomizu_apply, LinearMap.smul_apply, smul_eq_mul]
  ring

/-- **The Kulkarni–Nomizu product of symmetric forms is an algebraic curvature tensor.** If `h`
and `k` are symmetric bilinear forms on `V`, then `kulkarniNomizu h k` is an algebraic curvature
tensor. -/
theorem isAlgebraicCurvatureTensor_kulkarniNomizu {h k : V →ₗ[ℝ] V →ₗ[ℝ] ℝ} (hh : h.IsSymm)
    (hk : k.IsSymm) : IsAlgebraicCurvatureTensor (kulkarniNomizu h k) := by
  have h' : ∀ x y, h x y = h y x := fun x y ↦ by simpa using hh.eq x y
  have k' : ∀ x y, k x y = k y x := fun x y ↦ by simpa using hk.eq x y
  refine ⟨fun v w x y ↦ ?_, fun v w x y ↦ ?_, fun v w x y ↦ ?_, fun v w x y ↦ ?_⟩ <;>
    simp only [kulkarniNomizu_apply]
  · ring
  · ring
  · rw [h' x w, k' y v, h' y v, k' x w, h' x v, k' y w, h' y w, k' x v]
    ring
  · rw [k' x v, h' x v, h' w v, k' w v, k' x w, h' x w]
    ring

/-- The constant-curvature tensor `constantCurvature c` is `c / 2` times the Kulkarni–Nomizu
square of the inner product. -/
theorem constantCurvature_eq_smul_kulkarniNomizu (c : ℝ) :
    constantCurvature (V := V) c = (c / 2) • kulkarniNomizu (innerₗ V) (innerₗ V) := by
  ext v w x y
  simp only [constantCurvature_apply, LinearMap.smul_apply, kulkarniNomizu_apply,
    innerₗ_apply_apply, smul_eq_mul]
  ring

variable {ι : Type*} [Fintype ι]

private theorem finrank_eq_card (b : OrthonormalBasis ι ℝ V) :
    (Module.finrank ℝ V : ℝ) = Fintype.card ι := by
  rw [Module.finrank_eq_card_basis b.toBasis]

private theorem sum_inner_self (b : OrthonormalBasis ι ℝ V) :
    ∑ i, ⟪b i, b i⟫ = Module.finrank ℝ V := by
  have h : ∀ i, ⟪b i, b i⟫ = 1 := fun i ↦ by
    rw [real_inner_self_eq_norm_sq, b.orthonormal.1 i, one_pow]
  simp only [h, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  rw [finrank_eq_card b]

/-- The Ricci contraction is additive. -/
theorem ricciContraction_add (R₁ R₂ : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (b : OrthonormalBasis ι ℝ V) (v w : V) :
    ricciContraction (R₁ + R₂) b v w = ricciContraction R₁ b v w + ricciContraction R₂ b v w := by
  simp only [ricciContraction, LinearMap.add_apply, Finset.sum_add_distrib]

/-- The Ricci contraction is homogeneous. -/
theorem ricciContraction_smul (c : ℝ) (R : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (b : OrthonormalBasis ι ℝ V) (v w : V) :
    ricciContraction (c • R) b v w = c * ricciContraction R b v w := by
  simp only [ricciContraction, LinearMap.smul_apply, smul_eq_mul, Finset.mul_sum]

/-- The scalar contraction is additive. -/
theorem scalarContraction_add (R₁ R₂ : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (b : OrthonormalBasis ι ℝ V) :
    scalarContraction (R₁ + R₂) b = scalarContraction R₁ b + scalarContraction R₂ b := by
  simp only [scalarContraction, ricciContraction_add, Finset.sum_add_distrib]

/-- **Ricci contraction of a Kulkarni–Nomizu product with the inner product.** For a bilinear form
`h` on a real inner product space of dimension `n` with an orthonormal basis `b`,
`ricciContraction (kulkarniNomizu h g) b v w = (n - 2) h v w + (∑ᵢ h (b i) (b i)) ⟪v, w⟫`, where
`g = innerₗ V` is the inner product. -/
theorem ricciContraction_kulkarniNomizu_innerₗ (h : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (b : OrthonormalBasis ι ℝ V) (v w : V) :
    ricciContraction (kulkarniNomizu h (innerₗ V)) b v w =
      ((Module.finrank ℝ V : ℝ) - 2) * h v w + (∑ i, h (b i) (b i)) * ⟪v, w⟫ := by
  have h₁ : ∑ i, h (b i) w * ⟪v, b i⟫ = h v w := by
    calc ∑ i, h (b i) w * ⟪v, b i⟫ = h (∑ i, ⟪b i, v⟫ • b i) w := by
          simp [map_sum, map_smul, real_inner_comm, mul_comm]
      _ = h v w := by rw [b.sum_repr']
  have h₂ : ∑ i, h v (b i) * ⟪b i, w⟫ = h v w := by
    calc ∑ i, h v (b i) * ⟪b i, w⟫ = h v (∑ i, ⟪b i, w⟫ • b i) := by
          simp [map_sum, map_smul, mul_comm]
      _ = h v w := by rw [b.sum_repr']
  unfold ricciContraction
  simp only [kulkarniNomizu_apply, innerₗ_apply_apply, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum, sum_inner_self b, h₁, h₂]
  ring

/-- For a bilinear form `h` on a real inner product space of dimension `n` with an orthonormal
basis `b`, `scalarContraction (kulkarniNomizu h g) b = 2 (n - 1) ∑ᵢ h (b i) (b i)`, where
`g = innerₗ V`. -/
theorem scalarContraction_kulkarniNomizu_innerₗ (h : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (b : OrthonormalBasis ι ℝ V) :
    scalarContraction (kulkarniNomizu h (innerₗ V)) b =
      2 * ((Module.finrank ℝ V : ℝ) - 1) * ∑ i, h (b i) (b i) := by
  unfold scalarContraction
  simp only [ricciContraction_kulkarniNomizu_innerₗ, Finset.sum_add_distrib, ← Finset.mul_sum,
    sum_inner_self b]
  ring

/-- The Ricci contraction of a 4-linear form `R` in an orthonormal basis `b`, as a bilinear
form. -/
noncomputable def ricciForm (R : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (b : OrthonormalBasis ι ℝ V) : V →ₗ[ℝ] V →ₗ[ℝ] ℝ :=
  ∑ k, (R (b k)).compr₂ (LinearMap.applyₗ (b k))

/-- The value of `ricciForm R b` on `v, w` is `ricciContraction R b v w`. -/
@[simp]
theorem ricciForm_apply (R : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (b : OrthonormalBasis ι ℝ V)
    (v w : V) : ricciForm R b v w = ricciContraction R b v w := by
  simp [ricciForm, ricciContraction]

/-- The Ricci form does not depend on the orthonormal basis. -/
theorem ricciForm_eq_ricciForm {ι' : Type*} [Fintype ι'] (R : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (b : OrthonormalBasis ι ℝ V) (b' : OrthonormalBasis ι' ℝ V) : ricciForm R b = ricciForm R b' :=
  LinearMap.ext fun v ↦ LinearMap.ext fun w ↦ by
    simp only [ricciForm_apply, ricciContraction_eq_ricciContraction R b b']

/-- The **Schouten form** of a 4-linear form `R` on a real inner product space of dimension `n`, in
an orthonormal basis `b`: the bilinear form `(n - 2)⁻¹ (Ric - S / (2 (n - 1)) g)`, where
`Ric = ricciForm R b`, `S = scalarContraction R b` and `g = innerₗ V`. It does not depend on `b`
(`AlgebraicCurvatureTensor.schouten_eq_schouten`). Only `n ≥ 3` is meaningful: for `n = 2` the
convention `0⁻¹ = 0` makes it `0`, and for `n ≤ 1` it is junk. -/
noncomputable def schouten (R : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (b : OrthonormalBasis ι ℝ V) : V →ₗ[ℝ] V →ₗ[ℝ] ℝ :=
  ((Module.finrank ℝ V : ℝ) - 2)⁻¹ •
    (ricciForm R b - (scalarContraction R b / (2 * ((Module.finrank ℝ V : ℝ) - 1))) • innerₗ V)

/-- The value of the Schouten form `schouten R b` on `v, w`. -/
theorem schouten_apply (R : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (b : OrthonormalBasis ι ℝ V)
    (v w : V) :
    schouten R b v w = ((Module.finrank ℝ V : ℝ) - 2)⁻¹ * (ricciContraction R b v w -
      scalarContraction R b / (2 * ((Module.finrank ℝ V : ℝ) - 1)) * ⟪v, w⟫) := by
  simp [schouten]

/-- The Schouten form does not depend on the orthonormal basis. -/
theorem schouten_eq_schouten {ι' : Type*} [Fintype ι'] (R : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (b : OrthonormalBasis ι ℝ V) (b' : OrthonormalBasis ι' ℝ V) : schouten R b = schouten R b' := by
  rw [schouten, schouten, ricciForm_eq_ricciForm R b b',
    scalarContraction_eq_scalarContraction R b b']

/-- The **Weyl tensor** of a 4-linear form `R` in an orthonormal basis `b`: `R - P ⊙ g`, where
`P = schouten R b`, `g = innerₗ V` and `⊙` is the Kulkarni–Nomizu product. It does not depend on
`b` (`AlgebraicCurvatureTensor.weyl_eq_weyl`). Only `n ≥ 3` is meaningful: for `n = 2` the
Schouten form is `0`, so this is `R`, and for `n ≤ 1` it is junk. -/
noncomputable def weyl (R : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (b : OrthonormalBasis ι ℝ V) :
    V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ :=
  R + (-1 : ℝ) • kulkarniNomizu (schouten R b) (innerₗ V)

/-- The Weyl tensor does not depend on the orthonormal basis. -/
theorem weyl_eq_weyl {ι' : Type*} [Fintype ι'] (R : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (b : OrthonormalBasis ι ℝ V) (b' : OrthonormalBasis ι' ℝ V) : weyl R b = weyl R b' := by
  rw [weyl, weyl, schouten_eq_schouten R b b']

/-- The value of the Weyl tensor `weyl R b` on `v, w, x, y` is
`R v w x y - kulkarniNomizu (schouten R b) g v w x y`. -/
theorem weyl_apply (R : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (b : OrthonormalBasis ι ℝ V)
    (v w x y : V) :
    weyl R b v w x y = R v w x y - kulkarniNomizu (schouten R b) (innerₗ V) v w x y := by
  simp only [weyl, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
  ring

/-- **Weyl–Schouten decomposition.** By definition, every 4-linear form `R` is the sum of its Weyl
tensor and the Kulkarni–Nomizu product of its Schouten form with the inner product:
`weyl R b + kulkarniNomizu (schouten R b) g = R`. -/
theorem weyl_add_kulkarniNomizu_schouten (R : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (b : OrthonormalBasis ι ℝ V) :
    weyl R b + kulkarniNomizu (schouten R b) (innerₗ V) = R := by
  ext v w x y
  simp only [LinearMap.add_apply, weyl_apply]
  ring

/-- **The Weyl tensor is trace-free.** On a real inner product space of dimension at least `3`, the
Ricci contraction of the Weyl tensor `weyl R b` of any 4-linear form `R` vanishes, in every
orthonormal basis `b'`. -/
theorem ricciContraction_weyl (hn : 3 ≤ Module.finrank ℝ V)
    (R : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (b : OrthonormalBasis ι ℝ V) {ι' : Type*}
    [Fintype ι'] (b' : OrthonormalBasis ι' ℝ V) (v w : V) :
    ricciContraction (weyl R b) b' v w = 0 := by
  rw [ricciContraction_eq_ricciContraction _ b' b]
  have hn' : (3 : ℝ) ≤ Module.finrank ℝ V := by exact_mod_cast hn
  have hn2 : (Module.finrank ℝ V : ℝ) - 2 ≠ 0 := by linarith
  have hn1 : (Module.finrank ℝ V : ℝ) - 1 ≠ 0 := by linarith
  set n : ℝ := (Module.finrank ℝ V : ℝ) with hn_def
  have htr : ∑ i, schouten R b (b i) (b i) = scalarContraction R b / (2 * (n - 1)) := by
    have e : ∀ i, schouten R b (b i) (b i) = (n - 2)⁻¹ * ricciContraction R b (b i) (b i) -
        (n - 2)⁻¹ * (scalarContraction R b / (2 * (n - 1))) * ⟪b i, b i⟫ := fun i ↦ by
      rw [schouten_apply, ← hn_def]
      ring
    simp only [e, Finset.sum_sub_distrib, ← Finset.mul_sum, sum_inner_self b]
    rw [show ∑ i, ricciContraction R b (b i) (b i) = scalarContraction R b from rfl]
    field_simp
    ring
  simp only [weyl, ricciContraction_add, ricciContraction_smul,
    ricciContraction_kulkarniNomizu_innerₗ]
  rw [htr, schouten_apply, ← hn_def]
  field_simp
  ring

/-- The Schouten form of an algebraic curvature tensor is symmetric. -/
theorem isSymm_schouten {R : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ}
    (hR : IsAlgebraicCurvatureTensor R) (b : OrthonormalBasis ι ℝ V) :
    (schouten R b).IsSymm :=
  ⟨fun v w ↦ by simp [schouten_apply, hR.ricciContraction_comm b v w, real_inner_comm]⟩

/-- The Weyl tensor of an algebraic curvature tensor is an algebraic curvature tensor. -/
theorem isAlgebraicCurvatureTensor_weyl {R : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ}
    (hR : IsAlgebraicCurvatureTensor R) (b : OrthonormalBasis ι ℝ V) :
    IsAlgebraicCurvatureTensor (weyl R b) :=
  hR.add ((isAlgebraicCurvatureTensor_kulkarniNomizu (isSymm_schouten hR b) isSymm_inner).smul
    (-1))

/-- **Uniqueness of the Weyl–Schouten decomposition, Schouten part.** On a real inner product space
of dimension at least `3`, if a 4-linear form `R` is `W + h ⊙ g` for a 4-linear form `W` whose Ricci
contraction in the orthonormal basis `b` vanishes and a bilinear form `h`, then `h` is the Schouten
form `schouten R b`. -/
theorem schouten_eq_of_eq_add_kulkarniNomizu (hn : 3 ≤ Module.finrank ℝ V)
    {R W : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ} {h : V →ₗ[ℝ] V →ₗ[ℝ] ℝ}
    (b : OrthonormalBasis ι ℝ V) (hW : ∀ v w, ricciContraction W b v w = 0)
    (hRW : R = W + kulkarniNomizu h (innerₗ V)) : schouten R b = h := by
  have hn' : (3 : ℝ) ≤ Module.finrank ℝ V := by exact_mod_cast hn
  have hn2 : (Module.finrank ℝ V : ℝ) - 2 ≠ 0 := by linarith
  have hn1 : (Module.finrank ℝ V : ℝ) - 1 ≠ 0 := by linarith
  have hS : scalarContraction R b =
      2 * ((Module.finrank ℝ V : ℝ) - 1) * ∑ i, h (b i) (b i) := by
    rw [hRW, scalarContraction_add, scalarContraction_kulkarniNomizu_innerₗ]
    simp [scalarContraction, hW]
  ext v w
  rw [schouten_apply, hS, hRW, ricciContraction_add, hW, ricciContraction_kulkarniNomizu_innerₗ]
  field_simp
  ring

/-- **Uniqueness of the Weyl–Schouten decomposition, Weyl part.** On a real inner product space of
dimension at least `3`, if a 4-linear form `R` is `W + h ⊙ g` for a 4-linear form `W` whose Ricci
contraction in the orthonormal basis `b` vanishes and a bilinear form `h`, then `W` is the Weyl
tensor `weyl R b`. -/
theorem weyl_eq_of_eq_add_kulkarniNomizu (hn : 3 ≤ Module.finrank ℝ V)
    {R W : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ} {h : V →ₗ[ℝ] V →ₗ[ℝ] ℝ}
    (b : OrthonormalBasis ι ℝ V) (hW : ∀ v w, ricciContraction W b v w = 0)
    (hRW : R = W + kulkarniNomizu h (innerₗ V)) : weyl R b = W := by
  have hP := schouten_eq_of_eq_add_kulkarniNomizu hn b hW hRW
  ext v w x y
  rw [weyl_apply, hP, hRW, LinearMap.add_apply, LinearMap.add_apply, LinearMap.add_apply,
    LinearMap.add_apply]
  ring

end AlgebraicCurvatureTensor

namespace IsAlgebraicCurvatureTensor

open AlgebraicCurvatureTensor

variable {R : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ}

/-- The sectional curvature of an algebraic curvature tensor is symmetric in its two arguments. -/
theorem sectionalCurvature_comm (hR : IsAlgebraicCurvatureTensor R) (v w : V) :
    sectionalCurvature R v w = sectionalCurvature R w v := by
  rw [sectionalCurvature, sectionalCurvature, hR.pair_symm w v, wedgeNormSq, wedgeNormSq,
    real_inner_comm]
  ring

/-- **Curvature numerator on a plane.** If `R` is an algebraic curvature tensor, then for all
vectors `e₁, e₂` and real numbers `a, b, c, d`,
`R v w w v = (a d - b c) ^ 2 R e₁ e₂ e₂ e₁` with `v = a e₁ + b e₂` and `w = c e₁ + d e₂`. -/
theorem apply_eq_det_sq_mul_apply (hR : IsAlgebraicCurvatureTensor R) (e₁ e₂ : V) (a b c d : ℝ) :
    R (a • e₁ + b • e₂) (c • e₁ + d • e₂) (c • e₁ + d • e₂) (a • e₁ + b • e₂) =
      (a * d - b * c) ^ 2 * R e₁ e₂ e₂ e₁ := by
  have hr : ∀ v w x, R v w x x = 0 := fun v w x ↦ by linarith [hR.antisymm_right v w x x]
  have h₁ : R e₁ e₂ e₁ e₂ = -R e₁ e₂ e₂ e₁ := hR.antisymm_right e₁ e₂ e₁ e₂
  have h₂ : R e₂ e₁ e₂ e₁ = -R e₁ e₂ e₂ e₁ := hR.antisymm_left e₂ e₁ e₂ e₁
  have h₃ : R e₂ e₁ e₁ e₂ = R e₁ e₂ e₂ e₁ := by
    rw [hR.antisymm_left e₂ e₁ e₁ e₂, h₁, neg_neg]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
    hR.apply_self_left, hr, h₁, h₂, h₃]
  ring

end IsAlgebraicCurvatureTensor

namespace AlgebraicCurvatureTensor

/-- If `e₁, e₂` are orthonormal, then
`wedgeNormSq (a e₁ + b e₂) (c e₁ + d e₂) = (a d - b c) ^ 2`. -/
theorem wedgeNormSq_add_smul {e₁ e₂ : V} (h₁ : ‖e₁‖ = 1) (h₂ : ‖e₂‖ = 1) (h₁₂ : ⟪e₁, e₂⟫ = 0)
    (a b c d : ℝ) : wedgeNormSq (a • e₁ + b • e₂) (c • e₁ + d • e₂) = (a * d - b * c) ^ 2 := by
  have h₂₁ : ⟪e₂, e₁⟫ = 0 := by rw [real_inner_comm]; exact h₁₂
  have n₁ : ⟪e₁, e₁⟫ = 1 := by rw [real_inner_self_eq_norm_sq, h₁, one_pow]
  have n₂ : ⟪e₂, e₂⟫ = 1 := by rw [real_inner_self_eq_norm_sq, h₂, one_pow]
  simp only [wedgeNormSq, ← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right,
    real_inner_smul_left, real_inner_smul_right, n₁, n₂, h₁₂, h₂₁]
  ring

end AlgebraicCurvatureTensor

namespace IsAlgebraicCurvatureTensor

open AlgebraicCurvatureTensor

variable {R : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ}

/-- **Algebraic curvature tensors in dimension two.** If `R` is an algebraic curvature tensor on a
real inner product space with an orthonormal basis `b` indexed by `Fin 2`, then `R` is the
constant-curvature tensor `constantCurvature K` with `K = R (b 0) (b 1) (b 1) (b 0)`. -/
theorem eq_constantCurvature_of_orthonormalBasis_fin_two (hR : IsAlgebraicCurvatureTensor R)
    (b : OrthonormalBasis (Fin 2) ℝ V) :
    R = constantCurvature (R (b 0) (b 1) (b 1) (b 0)) := by
  refine hR.ext_of_sectionalCurvature (isAlgebraicCurvatureTensor_constantCurvature _)
    fun v w hvw ↦ ?_
  rw [sectionalCurvature_constantCurvature _ hvw]
  have hv : ⟪b 0, v⟫ • b 0 + ⟪b 1, v⟫ • b 1 = v := by
    simpa [Fin.sum_univ_two] using b.sum_repr' v
  have hw : ⟪b 0, w⟫ • b 0 + ⟪b 1, w⟫ • b 1 = w := by
    simpa [Fin.sum_univ_two] using b.sum_repr' w
  have hpos := wedgeNormSq_pos_iff.2 hvw
  have h₀ := b.orthonormal.1 0
  have h₁ := b.orthonormal.1 1
  have h₀₁ : ⟪b 0, b 1⟫ = 0 := b.orthonormal.2 (by decide)
  rw [← hv, ← hw, wedgeNormSq_add_smul h₀ h₁ h₀₁] at hpos
  rw [sectionalCurvature, ← hv, ← hw, hR.apply_eq_det_sq_mul_apply, wedgeNormSq_add_smul h₀ h₁ h₀₁]
  exact mul_div_cancel_left₀ _ hpos.ne'

/-- **Algebraic curvature tensors in dimension two, scalar form.** If `R` is an algebraic curvature
tensor on a real inner product space with an orthonormal basis `b` indexed by `Fin 2`, then
`R = (S / 4) • g ⊙ g`, where `S = scalarContraction R b` and `g = innerₗ V`. -/
theorem eq_smul_kulkarniNomizu_of_orthonormalBasis_fin_two (hR : IsAlgebraicCurvatureTensor R)
    (b : OrthonormalBasis (Fin 2) ℝ V) :
    R = (scalarContraction R b / 4) • kulkarniNomizu (innerₗ V) (innerₗ V) := by
  set K := R (b 0) (b 1) (b 1) (b 0)
  have h := hR.eq_constantCurvature_of_orthonormalBasis_fin_two b
  have hfin : (Module.finrank ℝ V : ℝ) = 2 := by
    rw [Module.finrank_eq_card_basis b.toBasis]
    simp
  have hS : scalarContraction R b = 2 * K := by
    rw [h, scalarContraction_constantCurvature, hfin]
    ring
  rw [hS, show 2 * K / 4 = K / 2 by ring, ← constantCurvature_eq_smul_kulkarniNomizu]
  exact h

/-- **Trace-free algebraic curvature tensors vanish in dimension three.** If `R` is an algebraic
curvature tensor on a real inner product space of dimension `3` whose Ricci contraction vanishes in
some orthonormal basis `b`, then `R = 0`. -/
theorem eq_zero_of_finrank_eq_three (hR : IsAlgebraicCurvatureTensor R)
    (hV : Module.finrank ℝ V = 3) {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ V)
    (hric : ∀ v w, ricciContraction R b v w = 0) : R = 0 := by
  refine hR.eq_zero_of_forall_apply_eq_zero fun v w ↦ ?_
  by_cases hvw : LinearIndependent ℝ ![v, w]
  swap
  · exact hR.apply_eq_zero_of_not_linearIndependent hvw
  -- An orthonormal pair `e₁, e₂` spanning the plane of `v, w`, by Gram–Schmidt.
  have hv0 : v ≠ 0 := by simpa using hvw.ne_zero 0
  have hvn : 0 < ‖v‖ := norm_pos_iff.2 hv0
  set e₁ : V := ‖v‖⁻¹ • v with he₁
  have he₁n : ‖e₁‖ = 1 := by
    rw [he₁, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hvn.ne']
  set u : V := w - ⟪e₁, w⟫ • e₁ with hu
  have hu0 : u ≠ 0 := by
    intro h0
    rw [hu, sub_eq_zero] at h0
    have := LinearIndependent.pair_iff.1 hvw (⟪e₁, w⟫ * ‖v‖⁻¹) (-1) (by
      rw [mul_smul, ← he₁, ← h0, neg_one_smul, add_neg_cancel])
    norm_num at this
  have hun : 0 < ‖u‖ := norm_pos_iff.2 hu0
  set e₂ : V := ‖u‖⁻¹ • u with he₂
  have he₂n : ‖e₂‖ = 1 := by
    rw [he₂, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hun.ne']
  have he₁₂ : ⟪e₁, e₂⟫ = 0 := by
    rw [he₂, real_inner_smul_right, hu, inner_sub_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, he₁n]
    ring
  have he₂₁ : ⟪e₂, e₁⟫ = 0 := by rw [real_inner_comm]; exact he₁₂
  have hv' : ‖v‖ • e₁ + (0 : ℝ) • e₂ = v := by
    rw [he₁, smul_smul ‖v‖ ‖v‖⁻¹ v, mul_inv_cancel₀ hvn.ne', one_smul, zero_smul, add_zero]
  have hw' : ⟪e₁, w⟫ • e₁ + ‖u‖ • e₂ = w := by
    rw [he₂, smul_smul ‖u‖ ‖u‖⁻¹ u, mul_inv_cancel₀ hun.ne', one_smul, hu]
    abel
  -- Extend `e₁, e₂` to an orthonormal basis `b'` of `V`.
  have : FiniteDimensional ℝ V := Module.Finite.of_basis b.toBasis
  obtain ⟨b', hb'⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq (𝕜 := ℝ)
    (ι := Fin 3) (by rw [hV, Fintype.card_fin]) (v := ![e₁, e₂, 0]) (s := {0, 1}) (by
      rw [orthonormal_iff_ite]
      rintro ⟨i, hi⟩ ⟨j, hj⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hi hj
      rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;>
        simp [he₁₂, he₂₁, he₁n, he₂n])
  have hb₀ : b' 0 = e₁ := by simpa using hb' 0 (by simp)
  have hb₁ : b' 1 = e₂ := by simpa using hb' 1 (by simp)
  -- The Ricci contraction in `b'` vanishes, which forces the sectional curvatures of the three
  -- coordinate planes to vanish.
  have hsum : ∀ i, ∑ k ∈ Finset.univ.erase i, sectionalCurvature R (b' i) (b' k) = 0 :=
    fun i ↦ by
      rw [← hR.ricciContraction_self_eq_sum_sectionalCurvature b' i,
        ricciContraction_eq_ricciContraction R b' b]
      exact hric _ _
  have h₀ := hsum 0
  have h₁ := hsum 1
  have h₂ := hsum 2
  rw [show Finset.univ.erase (0 : Fin 3) = {1, 2} by decide, Finset.sum_pair (by decide)] at h₀
  rw [show Finset.univ.erase (1 : Fin 3) = {0, 2} by decide, Finset.sum_pair (by decide),
    hR.sectionalCurvature_comm (b' 1) (b' 0)] at h₁
  rw [show Finset.univ.erase (2 : Fin 3) = {0, 1} by decide, Finset.sum_pair (by decide),
    hR.sectionalCurvature_comm (b' 2) (b' 0), hR.sectionalCurvature_comm (b' 2) (b' 1)] at h₂
  have hK : sectionalCurvature R (b' 0) (b' 1) = 0 := by linarith
  rw [sectionalCurvature_of_orthonormal R (b'.orthonormal.1 0) (b'.orthonormal.1 1)
    (b'.orthonormal.2 (by decide)), hb₀, hb₁] at hK
  rw [← hv', ← hw', hR.apply_eq_det_sq_mul_apply, hK, mul_zero]

/-- **The Weyl tensor vanishes in dimension three.** If `R` is an algebraic curvature tensor on a
real inner product space of dimension `3` and `b` is an orthonormal basis, then `weyl R b = 0`. -/
theorem weyl_eq_zero_of_finrank_eq_three (hR : IsAlgebraicCurvatureTensor R)
    (hV : Module.finrank ℝ V = 3) {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ V) :
    weyl R b = 0 :=
  (isAlgebraicCurvatureTensor_weyl hR b).eq_zero_of_finrank_eq_three hV b
    fun v w ↦ ricciContraction_weyl (by omega) R b b v w

/-- **Algebraic curvature tensors in dimension three.** If `R` is an algebraic curvature tensor on
a real inner product space of dimension `3` and `b` is an orthonormal basis, then
`R = P ⊙ g`, where `P = schouten R b` and `g = innerₗ V`. -/
theorem eq_kulkarniNomizu_schouten_of_finrank_eq_three (hR : IsAlgebraicCurvatureTensor R)
    (hV : Module.finrank ℝ V = 3) {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ V) :
    R = kulkarniNomizu (schouten R b) (innerₗ V) :=
  calc R = weyl R b + kulkarniNomizu (schouten R b) (innerₗ V) :=
        (weyl_add_kulkarniNomizu_schouten R b).symm
    _ = kulkarniNomizu (schouten R b) (innerₗ V) := by
        rw [hR.weyl_eq_zero_of_finrank_eq_three hV b, zero_add]

end IsAlgebraicCurvatureTensor
