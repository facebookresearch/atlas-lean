/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Normed.Ring.Lemmas
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Eigenvector bounds for matrices with nonnegative inverse

Let `C` be an invertible real matrix whose inverse has nonnegative entries, let `u` solve
`C u = 1` (the all-ones vector) and let `v ≠ 0` be an eigenvector, `C v = λ v` with `λ > 0`. Then
`|v i| / ‖v‖ ≤ λ u i` for every `i`, where `‖v‖` is the sup norm: writing `v = λ C⁻¹ v` and bounding
`|v j| ≤ ‖v‖` entrywise against the nonnegative `C⁻¹` gives `|v i| ≤ λ ‖v‖ (C⁻¹ 1) i`.
-/

@[expose] public section

open Matrix

namespace Matrix

/-- If `C` is a real matrix with `C⁻¹ * C = 1`, so `C` is invertible with inverse `C⁻¹`,
`C⁻¹` has nonnegative entries, `C u = 1` and `C v = λ v` with `λ > 0` and `v ≠ 0`, then
`|v i| / ‖v‖ ≤ λ u i` for every `i`, where `‖v‖` is the sup norm. -/
theorem abs_apply_div_norm_le_mul_of_inv_nonneg
    {N : ℕ}
    (C : Matrix (Fin N) (Fin N) ℝ)
    (u v : Fin N → ℝ)
    (lam : ℝ)
    (hCinv : C⁻¹ * C = 1)
    (hCinv_nonneg : ∀ i j, 0 ≤ (C⁻¹) i j)
    (hu : C *ᵥ u = fun _ => 1)
    (hv : C *ᵥ v = lam • v)
    (hlam : lam > 0)
    (hv0 : v ≠ 0) :
    ∀ i, |v i| / ‖v‖ ≤ lam * u i := by
  have hleft (x : Fin N → ℝ) : C⁻¹ *ᵥ (C *ᵥ x) = x := by
    calc
      C⁻¹ *ᵥ (C *ᵥ x) = (C⁻¹ * C) *ᵥ x := by
        rw [Matrix.mulVec_mulVec]
      _ = 1 *ᵥ x := by rw [hCinv]
      _ = x := by simp
  have hBu : C⁻¹ *ᵥ (fun _ => (1 : ℝ)) = u := by
    calc
      C⁻¹ *ᵥ (fun _ => (1 : ℝ)) = C⁻¹ *ᵥ (C *ᵥ u) := by rw [hu]
      _ = u := hleft u
  have hBv : C⁻¹ *ᵥ (lam • v) = v := by
    calc
      C⁻¹ *ᵥ (lam • v) = C⁻¹ *ᵥ (C *ᵥ v) := by rw [hv]
      _ = v := hleft v
  have hv_repr (i : Fin N) :
      v i = lam * ∑ j, (C⁻¹) i j * v j := by
    calc
      v i = (C⁻¹ *ᵥ (lam • v)) i := by rw [hBv]
      _ = ∑ j, (C⁻¹) i j * (lam * v j) := by
        simp [Matrix.mulVec, dotProduct]
      _ = lam * ∑ j, (C⁻¹) i j * v j := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j hj
        ring
  have hu_repr (i : Fin N) :
      u i = ∑ j, (C⁻¹) i j := by
    calc
      u i = (C⁻¹ *ᵥ (fun _ => (1 : ℝ))) i := by rw [hBu]
      _ = ∑ j, (C⁻¹) i j := by
        simp [Matrix.mulVec, dotProduct]
  have hvnorm : 0 < ‖v‖ := norm_pos_iff.mpr hv0
  intro i
  have habs_le (j : Fin N) : |v j| ≤ ‖v‖ := by
    simpa [Real.norm_eq_abs] using (norm_le_pi_norm v j)
  have hsum_abs :
      |∑ j, (C⁻¹) i j * v j| ≤
        ∑ j, (C⁻¹) i j * |v j| := by
    calc
      |∑ j, (C⁻¹) i j * v j| ≤
          ∑ j, |(C⁻¹) i j * v j| := by
        simpa only [Real.norm_eq_abs] using
          (norm_sum_le (Finset.univ : Finset (Fin N))
            (fun j : Fin N => (C⁻¹) i j * v j))
      _ = ∑ j, (C⁻¹) i j * |v j| := by
        apply Finset.sum_congr rfl
        intro j hj
        rw [abs_mul, abs_of_nonneg (hCinv_nonneg i j)]
  have hweighted :
      (∑ j, (C⁻¹) i j * |v j|) ≤
        ‖v‖ * ∑ j, (C⁻¹) i j := by
    calc
      (∑ j, (C⁻¹) i j * |v j|) ≤
          ∑ j, (C⁻¹) i j * ‖v‖ := by
        apply Finset.sum_le_sum
        intro j hj
        exact mul_le_mul_of_nonneg_left (habs_le j) (hCinv_nonneg i j)
      _ = ‖v‖ * ∑ j, (C⁻¹) i j := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j hj
        ring
  have hvi : |v i| ≤ lam * ‖v‖ * u i := by
    calc
      |v i| = |lam * ∑ j, (C⁻¹) i j * v j| := by rw [hv_repr i]
      _ = lam * |∑ j, (C⁻¹) i j * v j| := by
        rw [abs_mul, abs_of_pos hlam]
      _ ≤ lam * ∑ j, (C⁻¹) i j * |v j| :=
        mul_le_mul_of_nonneg_left hsum_abs (le_of_lt hlam)
      _ ≤ lam * (‖v‖ * ∑ j, (C⁻¹) i j) :=
        mul_le_mul_of_nonneg_left hweighted (le_of_lt hlam)
      _ = lam * ‖v‖ * u i := by
        rw [hu_repr i]
        ring
  apply (div_le_iff₀ hvnorm).2
  calc
    |v i| ≤ lam * ‖v‖ * u i := hvi
    _ = lam * u i * ‖v‖ := by ring

end Matrix
