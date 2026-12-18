/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Approximation.ChebyshevAnalytic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

/-! # Tests for the Chebyshev coefficient bound for analytic functions -/

namespace MathlibExtTest.Analysis.Approximation.ChebyshevAnalytic

open MathlibExt.Analysis.Approximation.ChebyshevInterpolationWanted
open Filter Topology

/-- A constant bounds the coefficient in degree zero by its norm. -/
example (c : ℂ) {ρ : ℝ} (hρ : 1 < ρ) : ‖chebCoeff (fun _ => c) 0‖ ≤ ‖c‖ :=
  (norm_chebCoeff_le_of_analytic hρ (f := fun _ => c) (differentiableOn_const c)
    fun _ _ => le_rfl).1

/-- Letting `ρ → ∞`, the higher Chebyshev coefficients of a constant vanish. -/
example (c : ℂ) {k : ℕ} (hk : 1 ≤ k) : chebCoeff (fun _ => c) k = 0 := by
  have hlim : Tendsto (fun ρ : ℝ => 2 * ‖c‖ * (ρ ^ k)⁻¹) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (by omega))).const_mul
      (2 * ‖c‖)
  refine norm_le_zero_iff.mp (ge_of_tendsto hlim ?_)
  filter_upwards [eventually_gt_atTop 1] with ρ hρ
  exact (norm_chebCoeff_le_of_analytic hρ (f := fun _ => c) (differentiableOn_const c)
    fun _ _ => le_rfl).2 k hk

/-- Points of the Bernstein ellipse `E_ρ` have norm less than its semi-major axis. -/
private theorem norm_lt_of_mem {ρ : ℝ} {z : ℂ} (hz : z ∈ bernsteinEllipse ρ) :
    ‖z‖ < (ρ + ρ⁻¹) / 2 := by
  have h : ‖(z - 1) + (z + 1)‖ ≤ ‖z - 1‖ + ‖z + 1‖ := norm_add_le _ _
  rw [show (z - 1) + (z + 1) = 2 * z by ring, norm_mul, Complex.norm_two] at h
  have hz' : ‖z - 1‖ + ‖z + 1‖ < ρ + ρ⁻¹ := hz
  linarith

/-- The exponential is bounded by `exp ((ρ + ρ⁻¹) / 2)` on `E_ρ`, so its Chebyshev coefficients
decay like `ρ^{-k}` for every `ρ > 1`. -/
example {ρ : ℝ} (hρ : 1 < ρ) {k : ℕ} (hk : 1 ≤ k) :
    ‖chebCoeff (fun x => Complex.exp x) k‖ ≤ 2 * Real.exp ((ρ + ρ⁻¹) / 2) * (ρ ^ k)⁻¹ := by
  refine (norm_chebCoeff_le_of_analytic hρ (f := Complex.exp)
    Complex.differentiable_exp.differentiableOn fun z hz => ?_).2 k hk
  rw [Complex.norm_exp]
  exact Real.exp_le_exp.mpr ((Complex.re_le_norm z).trans (norm_lt_of_mem hz).le)

open Set Real

-- Lebl's interval is half-open. Shift the argument by a full turn if it is negative.
example {w : ℂ} (hw : ‖w‖ = 1) :
    ∃ t ∈ Ico 0 (2 * π), Complex.exp ((t : ℂ) * Complex.I) = w := by
  have he := Complex.norm_mul_exp_arg_mul_I w
  simp only [hw, Complex.ofReal_one, one_mul] at he
  by_cases h : 0 ≤ w.arg
  · exact ⟨w.arg, ⟨h, by linarith [Complex.arg_le_pi w, Real.pi_pos]⟩, he⟩
  · refine ⟨w.arg + 2 * π, ⟨by linarith [Complex.neg_pi_lt_arg w, Real.pi_pos], by linarith⟩, ?_⟩
    push_cast; rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one, he]

-- The exercise also asks for the left-half step, starting only from right-half coverage.
example (hR : ∀ w : ℂ, ‖w‖ = 1 → 0 ≤ w.re →
      ∃ t ∈ Ico 0 (2 * π), Complex.exp ((t : ℂ) * Complex.I) = w)
    {w : ℂ} (hw : ‖w‖ = 1) (hl : w.re < 0) :
    ∃ t ∈ Ico 0 (2 * π), Complex.exp ((t : ℂ) * Complex.I) = w := by
  obtain ⟨t, ht, he⟩ := hR (-w) (by simpa using hw) (by simpa using hl.le)
  by_cases h : t < π
  · refine ⟨t + π, ⟨by linarith [ht.1, Real.pi_pos], by linarith⟩, ?_⟩
    push_cast; rw [add_mul, Complex.exp_add, he, Complex.exp_pi_mul_I]; ring
  · refine ⟨t - π, ⟨by linarith, by linarith [ht.2, Real.pi_pos]⟩, ?_⟩
    push_cast; rw [sub_mul, Complex.exp_sub, he, Complex.exp_pi_mul_I]; ring

-- Every boundary point has exactly one representative in a positive-height half-open period.
example {h : ℝ} (hh : 0 < h) {w : ℂ} (hw : ‖w - 1‖ + ‖w + 1‖ = 2 * Real.cosh h) :
    ∃! z : ℂ, (z.re ∈ Ico 0 (2 * π) ∧ z.im = h) ∧ Complex.cos z = w := by
  have H := bijOn_cos_horizontal_ellipse hh
  obtain ⟨z, hz, he⟩ := H.surjOn hw
  exact ⟨z, ⟨hz, he⟩, fun v hv => H.injOn hv.1 hz (hv.2.trans he.symm)⟩

-- The nonreal point i lies strictly inside the parameter-four ellipse and has a unique lift.
example : ∃! z : ℂ, (z.re ∈ Ico 0 (2 * π) ∧ z.im ∈ Ioo 0 (Real.log 4)) ∧
    Complex.cos z = Complex.I := by
  have H := bijOn_cos_strip_slit_bernsteinEllipse (Real.log_pos (by norm_num : (1 : ℝ) < 4))
  have hI : Complex.I ∈ bernsteinEllipse (Real.exp (Real.log 4)) := by
    change ‖Complex.I - 1‖ + ‖Complex.I + 1‖ < _
    rw [Real.exp_log (by norm_num : (0 : ℝ) < 4)]
    have h₁ := norm_sub_le Complex.I (1 : ℂ)
    have h₂ := norm_add_le Complex.I (1 : ℂ)
    norm_num at h₁ h₂ ⊢; linarith
  have hnot : Complex.I ∉ (fun x : ℝ => (x : ℂ)) '' Icc (-1) 1 := by
    rintro ⟨x, _, he⟩; have hi := congrArg Complex.im he; simp at hi
  obtain ⟨z, hz, he⟩ := H.surjOn ⟨hI, hnot⟩
  exact ⟨z, ⟨hz, he⟩, fun v hv => H.injOn hv.1 hz (hv.2.trans he.symm)⟩

-- Dropping the real slit would be incorrect, even for its interior point zero.
example {h : ℝ} (hh : 0 < h) {z : ℂ} (hr : z.re ∈ Ico 0 (2 * π)) (hi : z.im ∈ Ioo 0 h) :
    Complex.cos z ≠ 0 := by
  have H := (bijOn_cos_strip_slit_bernsteinEllipse hh).mapsTo (show _ from ⟨hr, hi⟩)
  intro he
  exact H.2 ⟨0, by norm_num [mem_Icc], by simpa using he.symm⟩

-- Height zero collapses the ellipse to a segment and loses injectivity on a full period.
example : ¬ InjOn Complex.cos {z : ℂ | z.re ∈ Ico 0 (2 * π) ∧ z.im = 0} := by
  intro hi
  let z : ℂ := (π / 2 : ℝ)
  let w : ℂ := (3 * π / 2 : ℝ)
  have hz : z.re ∈ Ico 0 (2 * π) ∧ z.im = 0 := by
    simp [z, mem_Ico]; constructor <;> linarith [Real.pi_pos]
  have hw : w.re ∈ Ico 0 (2 * π) ∧ w.im = 0 := by
    simp [w, mem_Ico]; constructor <;> linarith [Real.pi_pos]
  have he := hi hz hw (Complex.cos_eq_cos_iff.mpr ⟨1, Or.inr (by dsimp [z,w]; push_cast; ring)⟩)
  have hr := congrArg Complex.re he
  simp [z, w] at hr

end MathlibExtTest.Analysis.Approximation.ChebyshevAnalytic
