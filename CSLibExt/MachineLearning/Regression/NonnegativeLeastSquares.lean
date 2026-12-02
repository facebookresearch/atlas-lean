/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.Regression.LeastSquares

/-! # Attainment of nonnegative least squares for a nonnegative design -/

@[expose] public noncomputable section

namespace Cslib.MachineLearning.LeastSquares

open Matrix

/-- For a real `m × K` matrix `A` with nonnegative entries, finite `K`, and any real response
`y`, some `u ≥ 0` minimizes `rss A y u = ∑ j, (y j − ∑ k, A j k * u k)²` among all `u ≥ 0`.
Neither full rank, nonzero columns, a bound on the coefficients, nor uniqueness is required. -/
theorem exists_nnls {m : ℕ} {K : Type*} [Fintype K] (A : Matrix (Fin m) K ℝ)
    (hA : ∀ j k, 0 ≤ A j k) (y : Fin m → ℝ) :
    ∃ u : K → ℝ, 0 ≤ u ∧ IsMinOn (rss A y) (Set.Ici 0) u := by
  classical
  let E := rss A y 0
  let b := fun k => ∑ j, (|y j| + Real.sqrt E) / A j k
  have hterm (k j) : 0 ≤ (|y j| + Real.sqrt E) / A j k :=
    div_nonneg (add_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)) (hA j k)
  have hb : (0 : K → ℝ) ≤ b := fun k => Finset.sum_nonneg fun j _ => hterm k j
  have hz : (0 : K → ℝ) ∈ Set.Icc 0 b := ⟨le_rfl, hb⟩
  have hc : Continuous (rss A y) := by
    simp_rw [funext (rss_eq_sum A y)]
    unfold mulVec dotProduct
    fun_prop
  obtain ⟨u, hu, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨0, hz⟩ hc.continuousOn
  refine ⟨u, hu.1, fun v hv => ?_⟩
  by_cases he : rss A y v ≤ E
  · let w := fun k => min (v k) (b k)
    have hw : w ∈ Set.Icc 0 b := ⟨fun k => le_min (hv k) (hb k), fun k => min_le_right ..⟩
    have same (j : Fin m) : (A *ᵥ w) j = (A *ᵥ v) j := by
      apply Finset.sum_congr rfl
      intro k _
      rcases (hA j k).eq_or_lt with h | h
      · simp [← h]
      · have hy : (y j - (A *ᵥ v) j) ^ 2 ≤ E := (Finset.single_le_sum
          (f := fun t => (y t - (A *ᵥ v) t) ^ 2) (fun t _ => sq_nonneg _) (Finset.mem_univ j)).trans
          ((rss_eq_sum A y v) ▸ he)
        have hd : (A *ᵥ v) j - y j ≤ Real.sqrt E := Real.le_sqrt_of_sq_le (by rwa [sub_sq_comm])
        have hk : A j k * v k ≤ (A *ᵥ v) j := Finset.single_le_sum
          (fun l _ => mul_nonneg (hA j l) (hv l)) (Finset.mem_univ k)
        have hkj : v k ≤ (|y j| + Real.sqrt E) / A j k :=
          (le_div_iff₀ h).mpr (by linarith [le_abs_self (y j)])
        have hkb : v k ≤ b k := hkj.trans (Finset.single_le_sum
          (fun t _ => hterm k t) (Finset.mem_univ j))
        exact congrArg (A j k * ·) (min_eq_left hkb)
    exact (hmin hw).trans_eq (by simp only [rss_eq_sum, same])
  · exact (hmin hz).trans (le_of_not_ge he)

end Cslib.MachineLearning.LeastSquares
