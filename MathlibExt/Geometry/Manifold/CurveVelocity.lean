/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Geometry.Manifold.ContMDiff.Defs
public import Mathlib.Geometry.Manifold.MFDeriv.Defs

import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# Tangent vectors as velocities of curves

Let `M` be a `C^n` manifold, `n ≥ 1`, modelled on a real normed space with a model without
boundary. Every tangent vector `v` at `p` is the velocity at time `0` of a `C^n` curve
`γ : ℝ → M` defined on the whole real line, with `γ 0 = p` and `mfderiv 𝓘(ℝ) I γ 0 1 = v`.

The curve is read in the extended chart at `p` as `t ↦ x₀ + c · arctan (t / c) · v`, where `x₀`
is the image of `p`; since the arctangent is bounded and has derivative `1` at `0`, this is a
curve with velocity `v` at time `0` that stays in the chart target when `c > 0` is small.

## Main results

* `exists_contMDiff_curve_mfderiv_eq`: every tangent vector is the velocity of a `C^n` curve
  defined on all of `ℝ`.

## References

* J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Proposition 3.23 (boundaryless case).
* Adapted from a Lean formalization by Tsutomu Okano (toskua).
-/

@[expose] public section

open scoped Manifold Topology ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- For `c ≠ 0`, the function `t ↦ c · arctan (t / c)` has derivative `1` at `0`. -/
private theorem hasDerivAt_mul_arctan_div {c : ℝ} (hc : c ≠ 0) :
    HasDerivAt (fun t : ℝ ↦ c * Real.arctan (t / c)) 1 0 := by
  have h := ((Real.hasDerivAt_arctan (0 / c)).comp 0
    ((hasDerivAt_id (0 : ℝ)).div_const c)).const_mul c
  have e : c * (1 / (1 + (0 / c) ^ 2) * (1 / c)) = 1 := by
    rw [zero_div, zero_pow two_ne_zero, add_zero, div_one, one_mul, mul_one_div_cancel hc]
  rw [e] at h
  exact h

/-- **Every tangent vector is the velocity of a curve.** Let `M` be a `C^n` manifold, with
`n ≥ 1`, modelled on a real normed space with a model without boundary. For every point `p` and
every tangent vector `v` of `M` at `p`, there is a `C^n` curve `γ : ℝ → M`, defined on the whole
real line, such that `γ 0 = p` and the velocity of `γ` at time `0`, the manifold derivative of `γ`
at `0` applied to `1`, is `v`. -/
theorem exists_contMDiff_curve_mfderiv_eq {n : ℕ∞ω} [IsManifold I n M] [I.Boundaryless]
    (hn : 1 ≤ n) (p : M) (v : TangentSpace I p) :
    ∃ γ : ℝ → M, ContMDiff 𝓘(ℝ) I n γ ∧ γ 0 = p ∧
      mfderiv 𝓘(ℝ) I γ 0 (1 : ℝ) = v := by
  have : IsManifold I 1 M := IsManifold.of_le hn
  set φ := extChartAt I p
  set x₀ : E := φ p
  set w : E := v
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp (isOpen_extChartAt_target p) x₀
    (mem_extChartAt_target p)
  -- The curve in the chart: a bounded reparametrisation of the line through `x₀` along `w`.
  set c : ℝ := ε / (2 * (‖w‖ + 1))
  have hc : 0 < c := by positivity
  set ℓ : ℝ → E := fun t ↦ x₀ + (c * Real.arctan (t / c)) • w
  have hℓmem : ∀ t, ℓ t ∈ φ.target := by
    intro t
    apply hball
    rw [Metric.mem_ball, dist_eq_norm]
    change ‖x₀ + (c * Real.arctan (t / c)) • w - x₀‖ < ε
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos hc]
    have hat : |Real.arctan (t / c)| < 2 := by
      rw [abs_lt]
      constructor
      · linarith [Real.neg_pi_div_two_lt_arctan (t / c), Real.pi_le_four]
      · linarith [Real.arctan_lt_pi_div_two (t / c), Real.pi_le_four]
    calc c * |Real.arctan (t / c)| * ‖w‖ ≤ c * 2 * ‖w‖ := by gcongr
      _ = ε * (‖w‖ / (‖w‖ + 1)) := by
        simp only [c]
        field_simp
      _ < ε * 1 := by
        gcongr
        rw [div_lt_one (by positivity)]
        linarith
      _ = ε := mul_one ε
  have hℓC : ContDiff ℝ n ℓ :=
    contDiff_const.add ((contDiff_const.mul
      (Real.contDiff_arctan.comp (contDiff_id.div_const c))).smul contDiff_const)
  have hℓd : HasDerivAt ℓ w 0 := by
    have h := ((hasDerivAt_mul_arctan_div hc.ne').smul_const w).const_add x₀
    rw [one_smul] at h
    exact h
  -- The curve on the manifold.
  refine ⟨fun t ↦ φ.symm (ℓ t), fun t ↦ ?_, ?_, ?_⟩
  · exact ((contMDiffOn_extChartAt_symm (n := n) p).contMDiffAt
      ((isOpen_extChartAt_target p).mem_nhds (hℓmem t))).comp t hℓC.contMDiff.contMDiffAt
  · simp [ℓ, x₀, φ]
  · have hγ0 : φ.symm (ℓ 0) = p := by simp [ℓ, x₀, φ]
    have hγ : MDifferentiableAt 𝓘(ℝ) I (fun t ↦ φ.symm (ℓ t)) 0 :=
      (((contMDiffOn_extChartAt_symm (n := 1) p).contMDiffAt
        ((isOpen_extChartAt_target p).mem_nhds (hℓmem 0))).comp 0
        (hℓC.of_le hn).contMDiff.contMDiffAt).mdifferentiableAt one_ne_zero
    have hφ : MDifferentiableAt I 𝓘(ℝ, E) φ (φ.symm (ℓ 0)) := by
      rw [hγ0]
      exact mdifferentiableAt_extChartAt (mem_chart_source H p)
    have hcomp := mfderiv_comp (0 : ℝ) hφ hγ
    have hφγ : (φ ∘ fun t ↦ φ.symm (ℓ t)) = ℓ := funext fun t ↦ φ.right_inv (hℓmem t)
    rw [hφγ, hγ0, mfderiv_extChartAt_self] at hcomp
    have h1 : mfderiv 𝓘(ℝ) 𝓘(ℝ, E) ℓ 0 (1 : ℝ) =
        mfderiv 𝓘(ℝ) I (fun t ↦ φ.symm (ℓ t)) 0 (1 : ℝ) := by
      rw [hcomp]
      rfl
    rw [← h1, mfderiv_eq_fderiv, hℓd.hasFDerivAt.fderiv]
    exact one_smul ℝ w
