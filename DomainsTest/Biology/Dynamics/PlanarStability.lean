/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Dynamics.PlanarStability
import Mathlib.Tactic.FinCases

/-! Tests for `Domains.Biology.Dynamics.PlanarStability` on concrete `2 × 2` matrices: a stable
node `diag(-1, -2)`, the center `!![0, -1; 1, 0]` (eigenvalues `± i`), and the saddle
`diag(1, -1)`, through the Hurwitz and instability criteria, the spectrum, and the classification;
the polynomial forms on `z² + z + 1` and `z² - 3 z + 2`; and the family `!![p, -1; 1, p]`, with
trace `2 p` and determinant `p² + 1`, whose eigenvalues `p ± i` cross the imaginary axis at
`p = 0`. -/

open Matrix MathlibExt.Biology.Dynamics.PlanarStability

namespace MathlibExtTest.Biology.Dynamics.PlanarStability

/-- `diag(-1, -2)`: trace `-3 < 0 < 2 = det`, so it is Hurwitz. -/
example : (!![-1, 0; 0, -2] : Matrix (Fin 2) (Fin 2) ℝ).IsHurwitz := by
  rw [isHurwitz_iff_trace_neg_and_det_pos]
  norm_num [Matrix.trace_fin_two, Matrix.det_fin_two]

/-- Its classification is a stable node (`4 Δ = 8 ≤ 9 = τ²`). -/
example : linearType (-3) 2 = .stableNode :=
  linearType_eq_stableNode_iff.2 ⟨by norm_num, by norm_num, by norm_num⟩

/-- `i` is an eigenvalue of the rotation generator `!![0, -1; 1, 0]` (trace `0`, determinant
`1`). -/
example : Complex.I ∈ spectrum ℂ ((!![0, -1; 1, 0] : Matrix (Fin 2) (Fin 2) ℝ).map
    (algebraMap ℝ ℂ)) := by
  rw [mem_spectrum_iff_isCharRoot, IsCharRoot]
  simp [Matrix.trace_fin_two, Matrix.det_fin_two]

/-- The center is not Hurwitz: its eigenvalues lie on the imaginary axis. -/
example : ¬ (!![0, -1; 1, 0] : Matrix (Fin 2) (Fin 2) ℝ).IsHurwitz := by
  rw [isHurwitz_iff_trace_neg_and_det_pos]
  norm_num [Matrix.trace_fin_two]

/-- Nor does it have an eigenvalue with positive real part. -/
example : ¬ ∃ μ ∈ spectrum ℂ ((!![0, -1; 1, 0] : Matrix (Fin 2) (Fin 2) ℝ).map (algebraMap ℝ ℂ)),
    0 < μ.re := by
  rw [exists_spectrum_re_pos_iff]
  norm_num [Matrix.trace_fin_two, Matrix.det_fin_two]

example : linearType 0 1 = .center := linearType_eq_center_iff.2 ⟨one_pos, rfl⟩

/-- The saddle `diag(1, -1)` (determinant `-1 < 0`) has an eigenvalue with positive real part. -/
example : ∃ μ ∈ spectrum ℂ ((!![1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) ℝ).map (algebraMap ℝ ℂ)),
    0 < μ.re :=
  (exists_spectrum_re_pos_iff _).2 (Or.inr (by norm_num [Matrix.det_fin_two]))

example : linearType 0 (-1) = .saddle := linearType_eq_saddle_iff.2 (by norm_num)

/-- Polynomial forms: `z² + z + 1` (`τ = -1`, `Δ = 1`) is stable, `z² - 3 z + 2` (roots `1`, `2`)
is unstable, with `2` as a root. -/
example : IsLinearlyStable (-1) 1 := isLinearlyStable_iff.2 ⟨by norm_num, by norm_num⟩

example : IsLinearlyUnstable 3 2 := isLinearlyUnstable_iff.2 (Or.inl (by norm_num))

example : IsCharRoot 3 2 2 := by norm_num [IsCharRoot]

/-- Boundary probe: `τ = 0`, `Δ = 0` (a double zero root) is neither stable nor unstable. -/
example : ¬ IsLinearlyStable 0 0 ∧ ¬ IsLinearlyUnstable 0 0 := by
  rw [isLinearlyStable_iff, isLinearlyUnstable_iff]
  norm_num


/-! ### Eigenvalues crossing the imaginary axis -/

section Crossing

open Filter Topology

-- The family `!![p, -1; 1, p]`, with eigenvalues `p ± i`.
private def crossingFamily (p : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![p, -1; 1, p]

private theorem crossingFamily_trace (p : ℝ) : (crossingFamily p).trace = 2 * p := by
  simp [crossingFamily, Matrix.trace_fin_two]
  ring

private theorem crossingFamily_det (p : ℝ) : (crossingFamily p).det = p ^ 2 + 1 := by
  simp [crossingFamily, Matrix.det_fin_two]
  ring

private theorem crossingFamily_continuous : Continuous crossingFamily := by
  refine continuous_pi fun i => continuous_pi fun j => ?_
  fin_cases i <;> fin_cases j <;> simp [crossingFamily] <;> fun_prop

private theorem crossingFamily_neg : ∀ᶠ p in 𝓝[<] (0 : ℝ), (crossingFamily p).trace < 0 := by
  filter_upwards [self_mem_nhdsWithin] with p hp
  rw [crossingFamily_trace]
  linarith [Set.mem_Iio.1 hp]

private theorem crossingFamily_pos : ∀ᶠ p in 𝓝[>] (0 : ℝ), 0 < (crossingFamily p).trace := by
  filter_upwards [self_mem_nhdsWithin] with p hp
  rw [crossingFamily_trace]
  linarith [Set.mem_Ioi.1 hp]

private theorem crossingFamily_det_pos : 0 < (crossingFamily 0).det := by
  rw [crossingFamily_det]; norm_num

private theorem crossingFamily_trace_zero : (crossingFamily 0).trace = 0 := by
  rw [crossingFamily_trace]; norm_num

/-- For `p < 0` near `0`, `!![p, -1; 1, p]` is Hurwitz. -/
example : ∀ᶠ p in 𝓝[<] (0 : ℝ), (crossingFamily p).IsHurwitz :=
  (eigenvalues_cross_imaginaryAxis crossingFamily_continuous.continuousAt crossingFamily_det_pos
    crossingFamily_trace_zero crossingFamily_neg crossingFamily_pos).2.1

/-- For `p > 0` near `0`, it is not. -/
example : ∀ᶠ p in 𝓝[>] (0 : ℝ), ¬ (crossingFamily p).IsHurwitz :=
  (eigenvalues_cross_imaginaryAxis crossingFamily_continuous.continuousAt crossingFamily_det_pos
    crossingFamily_trace_zero crossingFamily_neg crossingFamily_pos).2.2.1.mono fun _ h => h.1

/-- At `p = 0` its eigenvalues are purely imaginary and nonzero. -/
example : ∀ w ∈ spectrum ℂ ((crossingFamily 0).map (algebraMap ℝ ℂ)), w.re = 0 ∧ w.im ≠ 0 :=
  (eigenvalues_cross_imaginaryAxis crossingFamily_continuous.continuousAt crossingFamily_det_pos
    crossingFamily_trace_zero crossingFamily_neg crossingFamily_pos).2.2.2

end Crossing

end MathlibExtTest.Biology.Dynamics.PlanarStability
