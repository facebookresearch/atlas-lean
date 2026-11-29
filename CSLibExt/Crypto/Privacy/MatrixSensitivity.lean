/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.Privacy.Basic
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Data.Matrix.Mul

/-!
# Sensitivity of a query matrix

Over a nonempty finite domain of record types, changing one histogram count by one changes the
answers of a real query matrix by a signed column. The maximum change in `ℓ₁` norm is the largest
column norm, attained by adding one record of a maximizing type to the empty histogram. Including
identical histograms among the neighbours adds only zero. The formula allows zero query rows.

## References

* Chao Li, Gerome Miklau, Michael Hay, Andrew McGregor and Vibhor Rastogi,
  *The matrix mechanism: optimizing linear counting queries under differential privacy*,
  The VLDB Journal 24 (2015), pp. 757–781, §3, Proposition 2.
-/

public section

open scoped Matrix

namespace Cslib.Crypto.Privacy

private theorem norm_mulVec_sub_of_add_single {m n : ℕ} (Q : Matrix (Fin m) (Fin n) ℝ)
    (y : Fin n → ℕ) (j : Fin n) :
    ‖WithLp.toLp 1
      (Q *ᵥ (fun k ↦ ((y + Pi.single j 1 : Fin n → ℕ) k : ℝ)) - Q *ᵥ (fun k ↦ (y k : ℝ)))‖ =
      ‖WithLp.toLp 1 (Q.col j)‖ := by
  rw [← Matrix.mulVec_sub]
  have h : (fun k ↦ ((y + Pi.single j 1 : Fin n → ℕ) k : ℝ)) - (fun k ↦ (y k : ℝ)) =
      Pi.single j 1 := by
    funext k
    by_cases hkj : k = j
    · subst k
      simp
    · simp [Pi.single_eq_of_ne hkj]
  rw [h, Matrix.mulVec_single_one]

/-- **ℓ₁ sensitivity of a query matrix.** For a real `m × n` matrix `Q` with `0 < n`, the greatest
`ℓ₁` norm of `Qx - Qy` over neighbouring natural-number histograms `x, y : Fin n → ℕ` is the
maximum `ℓ₁` norm of its columns. Counts are cast to reals before multiplication. The neighbouring
relation allows `x = y`, but the same value is attained with `x ≠ y` (one addition or removal).
When `m = 0`, every column and query difference has norm zero, the empty sum.
This is Li, Miklau, Hay, McGregor and Rastogi (2015), §3, Proposition 2, with identical neighbours
and the zero-row case made explicit. -/
theorem query_matrix_l1_sensitivity {m n : ℕ} (Q : Matrix (Fin m) (Fin n) ℝ) (hn : 0 < n) :
    let Δ := Finset.univ.sup' ⟨(⟨0, hn⟩ : Fin n), Finset.mem_univ _⟩
      (fun j ↦ ‖WithLp.toLp 1 (Q.col j)‖)
    IsGreatest {d : ℝ | ∃ x y : Fin n → ℕ, histogramAdj x y ∧
        d = ‖WithLp.toLp 1 (Q *ᵥ (fun j ↦ (x j : ℝ)) - Q *ᵥ (fun j ↦ (y j : ℝ)))‖} Δ ∧
      ∃ x y : Fin n → ℕ, histogramAdj x y ∧ x ≠ y ∧
        Δ = ‖WithLp.toLp 1 (Q *ᵥ (fun j ↦ (x j : ℝ)) - Q *ᵥ (fun j ↦ (y j : ℝ)))‖ := by
  dsimp only
  have hcols : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  let colNorm (j : Fin n) : ℝ := ‖WithLp.toLp 1 (Q.col j)‖
  have hle (j : Fin n) : colNorm j ≤ Finset.univ.sup' hcols colNorm :=
    Finset.le_sup' colNorm (Finset.mem_univ j)
  obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup' hcols colNorm
  have hne : (0 : Fin n → ℕ) + Pi.single j 1 ≠ 0 := by
    intro h
    simpa using congrFun h j
  have hadj : histogramAdj ((0 : Fin n → ℕ) + Pi.single j 1) 0 :=
    histogramAdj_iff_eq_or_add_single.mpr (Or.inr ⟨j, Or.inl rfl⟩)
  have hmax := hj.trans (norm_mulVec_sub_of_add_single Q 0 j).symm
  refine ⟨⟨⟨_, _, hadj, hmax⟩, ?_⟩, ⟨_, _, hadj, hne, hmax⟩⟩
  rintro d ⟨x, y, hxy, rfl⟩
  rcases histogramAdj_iff_eq_or_add_single.mp hxy with rfl | ⟨k, rfl | rfl⟩
  · simpa only [sub_self, WithLp.toLp_zero, norm_zero] using (norm_nonneg _).trans (hle j)
  · rw [norm_mulVec_sub_of_add_single]
    exact hle k
  · rw [WithLp.toLp_sub, norm_sub_rev, ← WithLp.toLp_sub, norm_mulVec_sub_of_add_single]
    exact hle k

end Cslib.Crypto.Privacy
