/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.PositiveGameReciprocalLP

/-! # Tests for reciprocal normalization in positive matrix games -/

open Matrix Convexity
open MathlibExt.GameTheory.PositiveGameReciprocalLP MathlibExt.GameTheory.ZeroSumLP

-- For a single row with constant payoff c, *any* column distribution supplies an optimizer.
-- Normalizing this specific optimizer must recover that distribution, not just some equilibrium.
example {n : ℕ} (c : ℝ) (hc : 0 < c) (q₀ : StdSimplex ℝ (Fin n)) :
    let A : Matrix (Fin 1) (Fin n) ℝ := Matrix.of fun _ _ => c
    matrixGameValue A = c ∧
      ∃ p : StdSimplex ℝ (Fin 1),
        MathlibExt.GameTheory.MixedNashExistence.IsMixedNash
          (MathlibExt.GameTheory.ZeroSumOptimal.zeroSumPayoffs A)
          (MathlibExt.GameTheory.ZeroSumOptimal.zeroSumProfile p q₀) := by
  intro A
  let x : Fin n → ℝ := fun j => q₀.weights j / c
  let y : Fin 1 → ℝ := fun _ => c⁻¹
  have hsum : ∑ j, x j = c⁻¹ := by
    simp [x, div_eq_mul_inv, ← Finset.sum_mul, q₀.total_of_fintype]
  have hrow (z : Fin n → ℝ) (i : Fin 1) : (A *ᵥ z) i = c * ∑ j, z j := by
    simp [A, mulVec, dotProduct, Finset.mul_sum]
  have hcol (w : Fin 1 → ℝ) (j : Fin n) : (Aᵀ *ᵥ w) j = c * w 0 := by
    simp [A, mulVec, dotProduct]
  have hx : IsColumnOptimum A x := by
    refine ⟨fun j => div_nonneg (StdSimplex.weights_nonneg j) hc.le, ?_, ?_⟩
    · intro i
      simp [hrow, hsum, hc.ne']
    · intro z _ hz
      rw [hsum, ← one_div, le_div_iff₀ hc, mul_comm]
      simpa only [hrow, Pi.one_apply] using hz 0
  have hn := Fin.pos_iff_nonempty.mpr (StdSimplex.nonempty q₀)
  have hy : IsRowOptimum A y := by
    refine ⟨fun _ => inv_nonneg.mpr hc.le, ?_, ?_⟩
    · intro j
      simp [hcol, y, hc.ne']
    · intro w _ hw
      simp only [Fin.sum_univ_one, y, ← one_div, div_le_iff₀ hc, mul_comm (w 0)]
      simpa only [hcol, Pi.one_apply] using hw ⟨0, hn⟩
  obtain ⟨_, _, hv, p, q, _, hq, _, _, hNash⟩ :=
    (positive_game_reciprocal_lp (by decide) hn (A := A) (fun _ _ => hc)).2 x y hx hy
  have eq : q = q₀ := by
    apply StdSimplex.ext
    ext j
    simp [hq, x, hsum, hc.ne']
  exact ⟨by simpa [hsum] using hv, p, eq ▸ hNash⟩
