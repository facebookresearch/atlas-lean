/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import PhyslibExt.SpaceSystems.TriadAttitude

/-!
# Tests for TRIAD attitude from two vector observations

On the standard basis vectors `e₀`, `e₁`, `e₂` with `r₁ = e₀`, `r₂ = e₁`, `b₁ = e₁`,
`b₂ = e₂`, the normalized cross products are `r₃ = e₂` and `b₃ = e₀`, and the TRIAD
matrix sends `e₀` to `e₁`, `e₂` to `e₀`, and (by matching inner products) `e₁` to `e₂`;
it has determinant one, and it is the unique rotation with this action. A second instance
with `b₂ = (3/5, 4/5, 0)` has mismatched inner products, so the TRIAD matrix provably
misses `b₂`.

Source: F. L. Markley, *Attitude Determination Using Two Vector Measurements*, NASA Goddard
Space Flight Center (1998), section "TRIAD", Eqs. (3)–(9) and the paragraph after Eq. (14),
https://ntrs.nasa.gov/citations/19990052720.
-/

open scoped RealInnerProductSpace Matrix

namespace MathlibExtTest.Physics.TriadAttitude

local notation "V3" => EuclideanSpace ℝ (Fin 3)

private noncomputable def e₀ : V3 := WithLp.toLp 2 ![1, 0, 0]
private noncomputable def e₁ : V3 := WithLp.toLp 2 ![0, 1, 0]
private noncomputable def e₂ : V3 := WithLp.toLp 2 ![0, 0, 1]
private noncomputable def f₂ : V3 := WithLp.toLp 2 ![3 / 5, 4 / 5, 0]

private noncomputable def T : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.vecMulVec (WithLp.ofLp e₁) (WithLp.ofLp e₀) +
  Matrix.vecMulVec
    (WithLp.ofLp (‖EuclideanSpace.cross e₁ e₂‖⁻¹ • EuclideanSpace.cross e₁ e₂))
    (WithLp.ofLp (‖EuclideanSpace.cross e₀ e₁‖⁻¹ • EuclideanSpace.cross e₀ e₁)) +
  Matrix.vecMulVec
    (WithLp.ofLp (EuclideanSpace.cross e₁
      (‖EuclideanSpace.cross e₁ e₂‖⁻¹ • EuclideanSpace.cross e₁ e₂)))
    (WithLp.ofLp (EuclideanSpace.cross e₀
      (‖EuclideanSpace.cross e₀ e₁‖⁻¹ • EuclideanSpace.cross e₀ e₁)))

private noncomputable def T' : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.vecMulVec (WithLp.ofLp e₀) (WithLp.ofLp e₀) +
  Matrix.vecMulVec
    (WithLp.ofLp (‖EuclideanSpace.cross e₀ f₂‖⁻¹ • EuclideanSpace.cross e₀ f₂))
    (WithLp.ofLp (‖EuclideanSpace.cross e₀ e₁‖⁻¹ • EuclideanSpace.cross e₀ e₁)) +
  Matrix.vecMulVec
    (WithLp.ofLp (EuclideanSpace.cross e₀
      (‖EuclideanSpace.cross e₀ f₂‖⁻¹ • EuclideanSpace.cross e₀ f₂)))
    (WithLp.ofLp (EuclideanSpace.cross e₀
      (‖EuclideanSpace.cross e₀ e₁‖⁻¹ • EuclideanSpace.cross e₀ e₁)))

private lemma norm_e₀ : ‖e₀‖ = 1 := by
  rw [EuclideanSpace.norm_eq]
  simp only [e₀, WithLp.ofLp_toLp, Fin.sum_univ_three, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
    Real.norm_eq_abs, abs_one, abs_zero]
  norm_num [Real.sqrt_one]

private lemma norm_e₁ : ‖e₁‖ = 1 := by
  rw [EuclideanSpace.norm_eq]
  simp only [e₁, WithLp.ofLp_toLp, Fin.sum_univ_three, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
    Real.norm_eq_abs, abs_one, abs_zero]
  norm_num [Real.sqrt_one]

private lemma norm_e₂ : ‖e₂‖ = 1 := by
  rw [EuclideanSpace.norm_eq]
  simp only [e₂, WithLp.ofLp_toLp, Fin.sum_univ_three, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
    Real.norm_eq_abs, abs_one, abs_zero]
  norm_num [Real.sqrt_one]

private lemma norm_f₂ : ‖f₂‖ = 1 := by
  rw [EuclideanSpace.norm_eq]
  simp only [f₂, WithLp.ofLp_toLp, Fin.sum_univ_three, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
    Real.norm_eq_abs, abs_zero]
  norm_num [Real.sqrt_one]

private lemma cross_e₀e₁ : EuclideanSpace.cross e₀ e₁ = e₂ := by
  simp only [e₀, e₁, e₂, EuclideanSpace.cross_apply]
  congr 1
  ext k
  fin_cases k <;> simp [cross_apply]

private lemma cross_e₁e₂ : EuclideanSpace.cross e₁ e₂ = e₀ := by
  simp only [e₁, e₂, e₀, EuclideanSpace.cross_apply]
  congr 1
  ext k
  fin_cases k <;> simp [cross_apply]

private lemma cross_e₀f₂ : EuclideanSpace.cross e₀ f₂ = (4 / 5 : ℝ) • e₂ := by
  apply WithLp.ofLp_injective
  simp only [EuclideanSpace.ofLp_cross, WithLp.ofLp_smul, e₀, f₂, e₂]
  ext k
  fin_cases k <;> simp [cross_apply, Pi.smul_apply]

private lemma ne_e₀ : e₀ ≠ 0 := by
  intro h
  have h2 := congrArg (fun v : V3 => WithLp.ofLp v 0) h
  simp [e₀] at h2

private lemma ne_e₂ : e₂ ≠ 0 := by
  intro h
  have h2 := congrArg (fun v : V3 => WithLp.ofLp v 2) h
  simp [e₂] at h2

private lemma cross_ne_01 : EuclideanSpace.cross e₀ e₁ ≠ 0 := by
  rw [cross_e₀e₁]
  exact ne_e₂

private lemma cross_ne_12 : EuclideanSpace.cross e₁ e₂ ≠ 0 := by
  rw [cross_e₁e₂]
  exact ne_e₀

private lemma cross_ne_0f : EuclideanSpace.cross e₀ f₂ ≠ 0 := by
  rw [cross_e₀f₂]
  exact smul_ne_zero (by norm_num) ne_e₂

private lemma cross_norm_01 : ‖EuclideanSpace.cross e₀ e₁‖ = 1 := by
  rw [cross_e₀e₁, norm_e₂]

private lemma cross_norm_12 : ‖EuclideanSpace.cross e₁ e₂‖ = 1 := by
  rw [cross_e₁e₂, norm_e₀]

private lemma hr₃e : ‖EuclideanSpace.cross e₀ e₁‖⁻¹ • EuclideanSpace.cross e₀ e₁ = e₂ := by
  rw [cross_norm_01, cross_e₀e₁, inv_one, one_smul]

private lemma hb₃e : ‖EuclideanSpace.cross e₁ e₂‖⁻¹ • EuclideanSpace.cross e₁ e₂ = e₀ := by
  rw [cross_norm_12, cross_e₁e₂, inv_one, one_smul]

private lemma inner_e₀e₁ : ⟪e₀, e₁⟫ = 0 := by
  simp [e₀, e₁, EuclideanSpace.inner_eq_ofLp_dotProduct, dotProduct,
    Fin.sum_univ_three]

private lemma inner_e₁e₂ : ⟪e₁, e₂⟫ = 0 := by
  simp [e₁, e₂, EuclideanSpace.inner_eq_ofLp_dotProduct, dotProduct,
    Fin.sum_univ_three]

private lemma inner_e₀f₂ : ⟪e₀, f₂⟫ = 3 / 5 := by
  simp [e₀, f₂, EuclideanSpace.inner_eq_ofLp_dotProduct, dotProduct,
    Fin.sum_univ_three]

example : T *ᵥ ![1, 0, 0] = ![0, 1, 0] := by
  obtain ⟨⟨-, hm1, -⟩, -, -⟩ :=
    MathlibExt.Physics.triad_attitude e₀ e₁ e₁ e₂ norm_e₀ norm_e₁ norm_e₁ norm_e₂ cross_ne_01
      cross_ne_12
  simpa [T, e₀, e₁] using hm1

example : T *ᵥ ![0, 0, 1] = ![1, 0, 0] := by
  obtain ⟨⟨-, -, hm3⟩, -, -⟩ :=
    MathlibExt.Physics.triad_attitude e₀ e₁ e₁ e₂ norm_e₀ norm_e₁ norm_e₁ norm_e₂ cross_ne_01
      cross_ne_12
  simp only [T, hr₃e, hb₃e] at hm3 ⊢
  simpa [e₂, e₀] using hm3

example : T.det = 1 := by
  obtain ⟨⟨hSO, -, -⟩, -, -⟩ :=
    MathlibExt.Physics.triad_attitude e₀ e₁ e₁ e₂ norm_e₀ norm_e₁ norm_e₁ norm_e₂ cross_ne_01
      cross_ne_12
  have h := (Matrix.mem_specialOrthogonalGroup_iff.mp hSO).2
  simpa [T] using h

example : T *ᵥ ![0, 1, 0] = ![0, 0, 1] := by
  obtain ⟨⟨-, -, -⟩, hiff, -⟩ :=
    MathlibExt.Physics.triad_attitude e₀ e₁ e₁ e₂ norm_e₀ norm_e₁ norm_e₁ norm_e₂ cross_ne_01
      cross_ne_12
  have hinner : ⟪e₁, e₂⟫ = ⟪e₀, e₁⟫ := by rw [inner_e₁e₂, inner_e₀e₁]
  have hmap := hiff.mpr hinner
  simpa [T, e₁, e₂] using hmap

example : T' *ᵥ WithLp.ofLp e₁ ≠ WithLp.ofLp f₂ := by
  obtain ⟨⟨-, -, -⟩, hiff, -⟩ :=
    MathlibExt.Physics.triad_attitude e₀ e₁ e₀ f₂ norm_e₀ norm_e₁ norm_e₀ norm_f₂ cross_ne_01
      cross_ne_0f
  intro hcon
  have hinner := hiff.mp (by simpa [T'] using hcon)
  rw [inner_e₀f₂, inner_e₀e₁] at hinner
  norm_num at hinner

example (A : Matrix (Fin 3) (Fin 3) ℝ) (hA : A ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (h1 : A *ᵥ WithLp.ofLp e₀ = WithLp.ofLp e₁)
    (h2 : A *ᵥ WithLp.ofLp e₁ = WithLp.ofLp e₂) : A = T := by
  obtain ⟨⟨-, -, -⟩, -, huniq⟩ :=
    MathlibExt.Physics.triad_attitude e₀ e₁ e₁ e₂ norm_e₀ norm_e₁ norm_e₁ norm_e₂ cross_ne_01
      cross_ne_12
  have hinner : ⟪e₁, e₂⟫ = ⟪e₀, e₁⟫ := by rw [inner_e₁e₂, inner_e₀e₁]
  have h := huniq hinner A hA h1 h2
  simpa [T] using h

end MathlibExtTest.Physics.TriadAttitude
