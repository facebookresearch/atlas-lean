/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.PopulationDynamics.PopulationGrowthSecondDerivatives
public import Domains.Biology.PopulationDynamics.NextGenerationVariations
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.LinearAlgebra.Eigenspace.Matrix
import Mathlib.Algebra.Polynomial.Eval.Coeff

/-! # When local sensitivities describe demographic spectral growth -/

@[expose] public section

open Matrix Filter ContinuousLinearMap
open scoped Topology ENNReal

namespace PopulationGrowth

private theorem radius_of_max {n : ℕ} {M : Matrix (Fin n) (Fin n) ℂ} {r : ℝ}
    (hr : 0 ≤ r) (hm : (r : ℂ) ∈ spectrum ℂ M) (hd : ∀ z ∈ spectrum ℂ M, ‖z‖ ≤ r) :
    (spectralRadius ℂ M).toReal = r := by
  have nr : (‖(r : ℂ)‖₊ : ℝ≥0∞) = ENNReal.ofReal r := by
    apply ENNReal.coe_inj.mpr
    apply NNReal.eq
    simp [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr, Real.coe_toNNReal _ hr]
  have eq : spectralRadius ℂ M = ENNReal.ofReal r := by
    rw [spectralRadius_eq_of_unital]
    apply le_antisymm
    · refine iSup₂_le fun z hz => ENNReal.coe_le_coe.mpr ?_
      exact_mod_cast (show ‖z‖ ≤ (r.toNNReal : ℝ) by rw [Real.coe_toNNReal _ hr]; exact hd z hz)
    · rw [← nr]
      exact le_iSup_of_le (r : ℂ) (le_iSup_of_le hm le_rfl)
  rw [eq, ENNReal.toReal_ofReal hr]

private theorem complex_mem {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (r : ℝ) (w : Fin n → ℝ)
    (hw : M *ᵥ w = r • w) (hn : w ≠ 0) : (r : ℂ) ∈ spectrum ℂ (M.map (algebraMap ℝ ℂ)) := by
  have realMem : r ∈ spectrum ℝ M := by
    rw [← Matrix.spectrum_toLin', ← Module.End.hasEigenvalue_iff_mem_spectrum]
    exact Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.mpr hw, hn⟩
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Matrix.charpoly_map]
  exact (Matrix.mem_spectrum_iff_isRoot_charpoly.mp realMem).map (algebraMap ℝ ℂ)

section Growth
open scoped Matrix.Norms.Elementwise

/-- Let `A(x)` be a parametrized real stage matrix. Suppose a real branch `L` is differentiable
near `x` with derivative differentiable at `x`, and `L(x)>0`. Near `x` it has a nonzero right
eigenvector of `A(y)` and every complex spectral value of `A(y)` has modulus at most `L(y)`.
Then the real value of the complex spectral radius agrees locally with `L`, and the Hessian of
the invasion exponent (the logarithm of that radius) is the log-eigenvalue Hessian. The bound
on all complex modes, not merely simplicity or positivity, selects the growth branch.

Sources: E. Shyu and H. Caswell, *Calculating second derivatives of population growth rates
for ecology and evolution* (2014), equations (39)–(45), doi:10.1111/2041-210X.12179.
The spectral-radius identification is derived here from the stated dominance condition. -/
theorem dominant_invasion_hessian {n s : ℕ} (A : (Fin s → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (L : (Fin s → ℝ) → ℝ) (x : Fin s → ℝ) (hp : 0 < L x)
    (heig : ∀ᶠ y in 𝓝 x, ∃ w : Fin n → ℝ, w ≠ 0 ∧ A y *ᵥ w = L y • w)
    (hdom : ∀ᶠ y in 𝓝 x, ∀ z ∈ spectrum ℂ ((A y).map (algebraMap ℝ ℂ)), ‖z‖ ≤ L y)
    (hd : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ L y) (hd' : DifferentiableAt ℝ (fderiv ℝ L) x) :
    let growth := fun y => (spectralRadius ℂ ((A y).map (algebraMap ℝ ℂ))).toReal
    growth =ᶠ[𝓝 x] L ∧ ∀ h k, fderiv ℝ (fderiv ℝ (fun y => Real.log (growth y))) x h k =
      fderiv ℝ (fderiv ℝ L) x h k / L x - fderiv ℝ L x h * fderiv ℝ L x k / (L x) ^ 2 := by
  let growth := fun y => (spectralRadius ℂ ((A y).map (algebraMap ℝ ℂ))).toReal
  have cont := (show DifferentiableAt ℝ L x from mem_of_mem_nhds hd).continuousAt
  have eq : growth =ᶠ[𝓝 x] L := by
    filter_upwards [heig, hdom, cont.eventually (Ioi_mem_nhds hp)] with y hy hm pos
    obtain ⟨w, hn, hw⟩ := hy
    exact radius_of_max (le_of_lt pos) (complex_mem _ _ w hw hn) hm
  refine ⟨eq, fun h k => ?_⟩
  have e : (fun y => Real.log (growth y)) =ᶠ[𝓝 x] fun y => Real.log (L y) :=
    eq.mono fun _ hy => congrArg Real.log hy
  rw [(e.fderiv (𝕜 := ℝ)).fderiv_eq]
  exact SecondDifferential.log_at hd hd' hp h k

end Growth

section Reproduction
open scoped Matrix.Norms.Operator

/-- Let `F` have no offspring rows except stage zero, `1 - U` be invertible, and the selected
entry of `F (1 - U)⁻¹` be **positive**. In a full neighborhood of `U` in real transition-matrix
space, the net reproductive rate (the real value of the complex spectral radius) equals that
selected entry. Its mixed transition Hessian is therefore the sum of the two indicated products
of entries of `F N` and `N = (1 - U)⁻¹`. Positivity excludes the cusp in the absolute value at zero.

Sources: E. Shyu and H. Caswell, *Calculating second derivatives of population growth rates
for ecology and evolution* (2014), equations (46)–(58), doi:10.1111/2041-210X.12179.
The local spectral-radius identification is derived here using the single nonzero row. -/
theorem single_offspring_reproductive_hessian {n : ℕ}
    (F U : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (hf : ∀ i j, i ≠ 0 → F i j = 0)
    (hu : IsUnit (1 - U)) (hp : 0 < (F * (1 - U)⁻¹) 0 0) :
    let R := fun X : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ => F * (1 - X)⁻¹
    let R₀ := fun X => (spectralRadius ℂ ((R X).map (algebraMap ℝ ℂ))).toReal
    let N := (1 - U)⁻¹
    R₀ =ᶠ[𝓝 U] (fun X => R X 0 0) ∧ ∀ i j k l,
      fderiv ℝ (fderiv ℝ R₀) U (Matrix.single i j 1) (Matrix.single k l 1) =
        (F * N) 0 i * N j k * N l 0 + (F * N) 0 k * N l i * N j 0 := by
  let R := fun X : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ => F * (1 - X)⁻¹
  let R₀ := fun X => (spectralRadius ℂ ((R X).map (algebraMap ℝ ℂ))).toReal
  have cm : ContinuousAt (fun X : Matrix (Fin (n+1)) (Fin (n+1)) ℝ => (1 - X)⁻¹) U := by
    have h := (contDiffAt_ringInverse (𝕜 := ℝ) (n := 2) hu.unit).continuousAt
    rw [hu.unit_spec] at h
    have hm := h.comp (continuousAt_const.sub continuousAt_id : ContinuousAt (fun X => 1 - X) U)
    simp only [Function.comp_def] at hm
    simpa only [Matrix.nonsing_inv_eq_ringInverse] using! hm
  have cr : ContinuousAt R U := continuousAt_const.mul cm
  have ce : ContinuousAt (fun X => R X 0 0) U := by fun_prop
  have eq : R₀ =ᶠ[𝓝 U] fun X => R X 0 0 := by
    filter_upwards [ce.eventually (Ioi_mem_nhds hp)] with X pos
    let f := algebraMap ℝ ℂ
    have rows : ∀ i j, i ≠ 0 → (F.map f) i j = 0 := by
      intro i j hi
      simp [Matrix.map_apply, hf i j hi]
    have roots := single_offspring_roots (F.map f) (((1 - X)⁻¹).map f) rows
    have hm : (R X).map f = F.map f * ((1 - X)⁻¹).map f := Matrix.map_mul
    have hc : (F.map f * ((1 - X)⁻¹).map f) 0 0 = (R X 0 0 : ℂ) :=
      congrArg (fun B : Matrix (Fin (n+1)) (Fin (n+1)) ℂ => B 0 0) hm.symm
    apply radius_of_max (le_of_lt pos)
    · rw [Matrix.mem_spectrum_iff_isRoot_charpoly, hm, ← hc]
      exact roots.1
    · intro z hz
      rw [Matrix.mem_spectrum_iff_isRoot_charpoly, hm] at hz
      rcases roots.2 z hz with rfl | h
      · simpa using (le_of_lt pos)
      · rw [h, hc, Complex.norm_real, Real.norm_eq_abs, abs_of_pos pos]
  refine ⟨eq, fun i j k l => ?_⟩
  rw [(eq.fderiv (𝕜 := ℝ)).fderiv_eq]
  exact single_stage_transition_hessian F U hu 0 i j k l

end Reproduction
end PopulationGrowth
