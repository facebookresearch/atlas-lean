/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.Matrix.PosDef.GreedyMinima
public import MathlibExt.LinearAlgebra.Matrix.PosDef.InhomogeneousMinimum
import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.RingTheory.PrincipalIdealDomain

/-!
# The inhomogeneous minimum and the first minimum of the inverse matrix

Let `Y` be a real symmetric positive definite `g × g` matrix with `g ≥ 1`, `μ(Y)` its
inhomogeneous minimum (`Matrix.PosDef.inhomogeneousMinimum`) and `λ₁(Y⁻¹)` the first minimum of
the lattice `ℤ^g` for the norm `‖x‖_{Y⁻¹} = √(ᵗx Y⁻¹ x)`, whose square is
`Matrix.PosDef.succMin` of `Y⁻¹` at the index `0`.

* `Matrix.PosDef.one_le_two_mul_inhomogeneousMinimum_mul_sqrt_succMin_inv`:
  `2 μ(Y) λ₁(Y⁻¹) ≥ 1`.

Source: P. Autissier, *Un lemme matriciel effectif*, arXiv:1104.5644, version 1, Lemme 2.1 and
its proof, p. 3.
-/

public section

open Matrix

namespace Matrix

variable {g : ℕ} {Y : Matrix (Fin g) (Fin g) ℝ}

namespace PosDef

/-- Cauchy–Schwarz for the dual norms: `(ᵗa b)² ≤ (ᵗa Y⁻¹ a) (ᵗb Y b)`. -/
private theorem sq_dotProduct_le (hY : Y.PosDef) (a b : Fin g → ℝ) :
    (a ⬝ᵥ b) ^ 2 ≤ (a ⬝ᵥ Y⁻¹ *ᵥ a) * (b ⬝ᵥ Y *ᵥ b) := by
  obtain ⟨B, rfl, hB⟩ := hY.exists_eq_transpose_mul_self
  have hBt : IsUnit Bᵀ.det := by rw [det_transpose]; exact hB.isUnit
  set u := Bᵀ⁻¹ *ᵥ a with hu
  have h1 : a ⬝ᵥ b = u ⬝ᵥ (B *ᵥ b) := by
    have huB : u ᵥ* B = Bᵀ *ᵥ u := by rw [← vecMul_transpose, transpose_transpose]
    rw [dotProduct_mulVec, huB, hu, mulVec_mulVec, mul_nonsing_inv _ hBt, one_mulVec]
  have h2 : a ⬝ᵥ (Bᵀ * B)⁻¹ *ᵥ a = u ⬝ᵥ u := by
    rw [mul_inv_rev, ← mulVec_mulVec, dotProduct_mulVec, ← transpose_transpose B⁻¹,
      vecMul_transpose, transpose_nonsing_inv]
  rw [h1, h2, dotProduct_transpose_mul_self_mulVec]
  simpa [dotProduct, sq] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u (B *ᵥ b)

/-- An integral vector `v ≠ 0` minimizing a positive definite form on `ℤ^g ∖ {0}` has coprime
coordinates: some `m ∈ ℤ^g` has `∑ᵢ mᵢ vᵢ = 1`. Otherwise the coordinates have a common
divisor `d` with `|d| ≥ 2`, and `v / d` has a smaller value of the form. -/
private theorem exists_sum_mul_eq_one (hY : Y.PosDef) {v : Fin g → ℤ} (hv0 : v ≠ 0)
    (hmin : ∀ y : Fin g → ℤ, y ≠ 0 → (Int.cast ∘ v : Fin g → ℝ) ⬝ᵥ Y *ᵥ (Int.cast ∘ v) ≤
      (Int.cast ∘ y : Fin g → ℝ) ⬝ᵥ Y *ᵥ (Int.cast ∘ y)) :
    ∃ m : Fin g → ℤ, ∑ i, m i * v i = 1 := by
  set I : Ideal ℤ := Ideal.span (Set.range v)
  set d := Submodule.IsPrincipal.generator I
  have hmem : ∀ i, ∃ s : ℤ, v i = s • d := fun i ↦
    (Submodule.IsPrincipal.mem_iff_eq_smul_generator I).mp (Ideal.subset_span ⟨i, rfl⟩)
  choose w hw using hmem
  have hvw : (Int.cast ∘ v : Fin g → ℝ) = (d : ℝ) • (Int.cast ∘ w : Fin g → ℝ) := by
    ext i
    simp [hw i, mul_comm]
  have hw0 : w ≠ 0 := by
    rintro rfl
    exact hv0 (funext fun i ↦ by simp [hw i])
  have hwc : (Int.cast ∘ w : Fin g → ℝ) ≠ 0 := fun h ↦
    hw0 (funext fun i ↦ by simpa using congrFun h i)
  have hpos : 0 < (Int.cast ∘ w : Fin g → ℝ) ⬝ᵥ Y *ᵥ (Int.cast ∘ w) := by
    simpa using hY.dotProduct_mulVec_pos hwc
  have hle := hmin w hw0
  rw [hvw, smul_dotProduct, mulVec_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
    ← mul_assoc] at hle
  have hd2 : (d : ℝ) * d ≤ 1 := by nlinarith
  have hd2' : d * d ≤ 1 := by exact_mod_cast hd2
  have hd0 : d ≠ 0 := by
    rintro hd
    exact hv0 (funext fun i ↦ by simp [hw i, hd])
  have hunit : IsUnit d := by
    rw [Int.isUnit_iff]
    have : -1 ≤ d ∧ d ≤ 1 := by constructor <;> nlinarith
    omega
  have h1 : (1 : ℤ) ∈ I := by
    rw [← Ideal.span_singleton_generator I, Ideal.span_singleton_eq_top.mpr hunit]
    exact Submodule.mem_top
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).mp h1
  exact ⟨c, by simpa using hc⟩

/-- **The inhomogeneous minimum and the first minimum of the inverse matrix.** Let `g ≥ 1` and
`Y` a real symmetric positive definite `g × g` matrix, with inhomogeneous minimum `μ(Y)`
(`Matrix.PosDef.inhomogeneousMinimum`). Let `λ₁(Y⁻¹) = min_{m ∈ ℤ^g ∖ {0}} ‖m‖_{Y⁻¹}` be the
first minimum of `ℤ^g` for the norm `‖x‖_{Y⁻¹} = √(ᵗx Y⁻¹ x)`; it is the square root of
`Matrix.PosDef.succMin` of `Y⁻¹` at the index `0`, which `Matrix.PosDef.successiveMinima_properties`
characterizes as `min {ᵗm Y⁻¹ m : m ∈ ℤ^g ∖ {0}}`. Then `2 μ(Y) λ₁(Y⁻¹) ≥ 1`.

Choose `γ ∈ ℤ^g` with `‖γ‖_{Y⁻¹} = λ₁(Y⁻¹)`. By minimality its coordinates are coprime, so some
`m ∈ ℤ^g` has `ᵗγ m = 1`. For `x = m / 2` and every `n ∈ ℤ^g`,
`1 ≤ |1 - 2 ᵗγ n| = 2 |ᵗγ (x - n)| ≤ 2 ‖γ‖_{Y⁻¹} ‖x - n‖_Y`, by the Cauchy–Schwarz inequality
`ᵗa b ≤ ‖a‖_{Y⁻¹} ‖b‖_Y`. Hence `2 ψ_Y(x) λ₁(Y⁻¹) ≥ 1` for the distance `ψ_Y` to `ℤ^g`
(`Matrix.PosDef.intLatticeDist`), and `μ(Y) ≥ ψ_Y(x)`.

Source: P. Autissier, *Un lemme matriciel effectif*, arXiv:1104.5644, version 1, Lemme 2.1 and
its proof, p. 3. -/
theorem one_le_two_mul_inhomogeneousMinimum_mul_sqrt_succMin_inv (hY : Y.PosDef) (hg : 0 < g) :
    1 ≤ 2 * hY.inhomogeneousMinimum * √(hY.inv.succMin ⟨0, hg⟩) := by
  set γ := hY.inv.greedyMinVec ⟨0, hg⟩
  have hv := hY.inv.isGreedyMinima_greedyMinVec
  have hγ0 : γ ≠ 0 := fun h ↦ hv.cast_ne_zero ⟨0, hg⟩ (by
    rw [show hY.inv.greedyMinVec _ = γ from rfl, h]
    ext
    simp)
  obtain ⟨m, hm⟩ := exists_sum_mul_eq_one hY.inv hγ0 fun y hy ↦ hv.le_of_ne_zero hg hy
  set lam := √(hY.inv.succMin ⟨0, hg⟩)
  have hlam : 0 < lam := Real.sqrt_pos.mpr (hY.inv.succMin_pos _)
  set x : Fin g → ℝ := (1 / 2 : ℝ) • (Int.cast ∘ m : Fin g → ℝ)
  have key : ∀ n : Fin g → ℤ,
      1 / (2 * lam) ≤ √((x - Int.cast ∘ n) ⬝ᵥ Y *ᵥ (x - Int.cast ∘ n)) := by
    intro n
    set z := x - Int.cast ∘ n
    set k : ℤ := ∑ i, γ i * n i
    have hdot : (Int.cast ∘ γ : Fin g → ℝ) ⬝ᵥ z = (1 - 2 * k : ℤ) / 2 := by
      have hm' : ∑ i, γ i * m i = 1 := by simpa [mul_comm] using hm
      have e1 : (Int.cast ∘ γ : Fin g → ℝ) ⬝ᵥ (Int.cast ∘ m : Fin g → ℝ) = 1 := by
        simp only [dotProduct, Function.comp_apply]
        exact_mod_cast hm'
      have e2 : (Int.cast ∘ γ : Fin g → ℝ) ⬝ᵥ (Int.cast ∘ n : Fin g → ℝ) = k := by
        simp only [dotProduct, Function.comp_apply, k]
        push_cast
        rfl
      simp only [z, x]
      rw [dotProduct_sub, dotProduct_smul, e1, e2]
      push_cast
      ring
    have hodd : (1 : ℝ) ≤ |((1 - 2 * k : ℤ) : ℝ)| := by
      have : (1 : ℤ) ≤ |1 - 2 * k| := by
        rcases le_or_gt 0 (1 - 2 * k) with h | h
        · rw [abs_of_nonneg h]; omega
        · rw [abs_of_neg h]; omega
      exact_mod_cast this
    have hcs := sq_dotProduct_le hY (Int.cast ∘ γ) z
    rw [hdot] at hcs
    have hsucc : (Int.cast ∘ γ : Fin g → ℝ) ⬝ᵥ Y⁻¹ *ᵥ (Int.cast ∘ γ) = lam ^ 2 := by
      rw [Real.sq_sqrt (hY.inv.succMin_pos _).le]
      rfl
    rw [hsucc] at hcs
    have hQ : 0 ≤ z ⬝ᵥ Y *ᵥ z := by simpa using hY.posSemidef.dotProduct_mulVec_nonneg z
    have h4 : 1 ≤ 4 * lam ^ 2 * (z ⬝ᵥ Y *ᵥ z) := by
      have : (1 : ℝ) ≤ ((1 - 2 * k : ℤ) : ℝ) ^ 2 := by
        rw [← sq_abs]; nlinarith
      nlinarith
    rw [div_le_iff₀ (by positivity)]
    calc (1 : ℝ) ≤ √(z ⬝ᵥ Y *ᵥ z * (2 * lam) ^ 2) := Real.one_le_sqrt.mpr (by nlinarith)
      _ = √(z ⬝ᵥ Y *ᵥ z) * (2 * lam) := by
        rw [Real.sqrt_mul hQ, Real.sqrt_sq (by positivity)]
  have hμ := (hY.intLatticeDist_le_inhomogeneousMinimum x).trans' (hY.le_intLatticeDist key)
  rw [div_le_iff₀ (by positivity)] at hμ
  linarith

end PosDef

end Matrix
