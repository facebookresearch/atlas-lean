/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Petrov–Galerkin projection for linear systems

A projection step for `A *ᵥ x = b` seeks a point in an affine trial space whose residual is
orthogonal to a test space. When the two spaces coincide, this is the Galerkin condition;
otherwise the projection is oblique. Matrices of trial and test vectors give a reduced system
whose nonsingularity guarantees a unique approximation, without a nonsingularity assumption
on the original matrix.

## References

* Y. Saad, *Iterative Methods for Sparse Linear Systems*, 2nd ed., SIAM, 2003,
  §5.1.1–5.1.2, equations (5.3)–(5.7),
  <https://www-users.cse.umn.edu/~saad/IterMethBook_2ndEd.pdf>.
-/

open scoped Matrix

namespace Matrix

variable {n m : Type*} [Fintype n] [Fintype m]

/-- The Petrov–Galerkin conditions for a linear system at starting point `x₀`: the correction
`x - x₀` lies in the trial space `K`, and the residual `b - A *ᵥ x` is orthogonal to the
whole test space `L` for the real coordinate dot product. Taking `L = K` gives the orthogonal
(Galerkin) case; distinct spaces give the oblique case. -/
@[expose] public def IsPetrovGalerkinApproximation (A : Matrix n n ℝ) (b x₀ : n → ℝ)
    (K L : Submodule ℝ (n → ℝ)) (x : n → ℝ) : Prop :=
  x - x₀ ∈ K ∧ ∀ w ∈ L, w ⬝ᵥ (b - A *ᵥ x) = 0

private theorem dotProduct_eq_zero_on_range_iff (W : Matrix n m ℝ) (r : n → ℝ) :
    (∀ w ∈ LinearMap.range W.mulVecLin, w ⬝ᵥ r = 0) ↔ Wᵀ *ᵥ r = 0 := by
  classical
  have hdot (z : m → ℝ) : z ⬝ᵥ (Wᵀ *ᵥ r) = (W *ᵥ z) ⬝ᵥ r := by
    rw [dotProduct_transpose_mulVec, dotProduct_comm]
  constructor
  · intro h
    funext j
    have hw : W *ᵥ (Pi.single j 1 : m → ℝ) ∈ LinearMap.range W.mulVecLin :=
      ⟨Pi.single j 1, mulVecLin_apply _ _⟩
    simpa only [Pi.zero_apply, single_dotProduct, one_mul] using
      (hdot (Pi.single j 1)).trans (h _ hw)
  · intro h w hw
    obtain ⟨z, rfl⟩ := hw
    rw [mulVecLin_apply, ← hdot, h, dotProduct_zero]

/-- **Reduced Petrov–Galerkin system.** If the column spans of `V` and `W` are the trial and
test spaces, respectively, the projection conditions are equivalent to finding `y` with
`x = x₀ + V *ᵥ y` and `(Wᵀ * A * V) *ᵥ y = Wᵀ *ᵥ (b - A *ᵥ x₀)`. In particular this holds
for basis matrices of equal-dimensional spaces; column independence is not needed for the
characterization. -/
public theorem petrovGalerkin_iff_exists (A : Matrix n n ℝ) (b x₀ x : n → ℝ)
    (V W : Matrix n m ℝ) :
    A.IsPetrovGalerkinApproximation b x₀ (LinearMap.range V.mulVecLin)
      (LinearMap.range W.mulVecLin) x ↔
      ∃ y : m → ℝ, x = x₀ + V *ᵥ y ∧ (Wᵀ * A * V) *ᵥ y = Wᵀ *ᵥ (b - A *ᵥ x₀) := by
  have hres (y : m → ℝ) :
      Wᵀ *ᵥ (b - A *ᵥ (x₀ + V *ᵥ y)) =
        Wᵀ *ᵥ (b - A *ᵥ x₀) - (Wᵀ * A * V) *ᵥ y := by
    rw [mulVec_add, ← sub_sub, mulVec_sub, mulVec_mulVec, mulVec_mulVec]
  unfold IsPetrovGalerkinApproximation
  rw [dotProduct_eq_zero_on_range_iff]
  constructor
  · rintro ⟨⟨y, hy⟩, hr⟩
    rw [mulVecLin_apply] at hy
    have hx : x = x₀ + V *ᵥ y := by rw [hy, add_comm x₀, sub_add_cancel]
    rw [hx, hres, sub_eq_zero] at hr
    exact ⟨y, hx, hr.symm⟩
  · rintro ⟨y, rfl, hy⟩
    refine ⟨⟨y, ?_⟩, ?_⟩
    · simp [add_comm x₀]
    · rw [hres, hy, sub_self]

/-- If the reduced Petrov–Galerkin matrix `Wᵀ * A * V` is nonsingular, the unique approximation
is obtained by applying its inverse to the projected initial residual and adding the resulting
trial-space correction to `x₀`. -/
public theorem petrovGalerkin_iff_eq_of_isUnit_det [DecidableEq m]
    (A : Matrix n n ℝ) (b x₀ x : n → ℝ) (V W : Matrix n m ℝ)
    (hM : IsUnit (Wᵀ * A * V).det) :
    A.IsPetrovGalerkinApproximation b x₀ (LinearMap.range V.mulVecLin)
      (LinearMap.range W.mulVecLin) x ↔
      x = x₀ + V *ᵥ ((Wᵀ * A * V)⁻¹ *ᵥ (Wᵀ *ᵥ (b - A *ᵥ x₀))) := by
  let M := Wᵀ * A * V
  let r := Wᵀ *ᵥ (b - A *ᵥ x₀)
  let y₀ := M⁻¹ *ᵥ r
  have hy₀ : M *ᵥ y₀ = r := by
    change M *ᵥ (M⁻¹ *ᵥ r) = r
    rw [mulVec_mulVec, M.mul_nonsing_inv hM, one_mulVec]
  rw [petrovGalerkin_iff_exists]
  change (∃ y : m → ℝ, x = x₀ + V *ᵥ y ∧ M *ᵥ y = r) ↔ x = x₀ + V *ᵥ y₀
  constructor
  · rintro ⟨y, hx, hy⟩
    have h := congrArg (M⁻¹ *ᵥ ·) hy
    rw [mulVec_mulVec, M.nonsing_inv_mul hM, one_mulVec] at h
    change y = y₀ at h
    rwa [← h]
  · intro hx
    exact ⟨y₀, hx, hy₀⟩

end Matrix
