/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.AngularSynchronizationShared
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Noiseless angular synchronization

In the rank-one model, the argument of the correlation supplies a single aligning phase.
Expanding the squared alignment error identifies all the maximizers on the sphere. The
projected power iteration also works from non-spectral starts with nonzero correlation.
-/

public section

namespace MathlibExt.Probability.AngularSynchronizationShared

open Matrix Complex Finset
open scoped ComplexConjugate

variable {n : ℕ} {z x : Fin n → ℂ}

private theorem energy (hz : IsPhaseVector z) : ∑ i, ‖z i‖ ^ 2 = (n : ℝ) := by
  simp [show ∀ i, ‖z i‖ = 1 from hz]

private theorem self_corr (hz : IsPhaseVector z) : star z ⬝ᵥ z = (n : ℂ) := by
  have h := congrArg Complex.ofReal (energy hz)
  simp only [ofReal_sum, Complex.sq_norm, normSq_eq_conj_mul_self, ofReal_natCast] at h
  exact h

private theorem apply_signal (z x : Fin n → ℂ) :
    vecMulVec z (star z) *ᵥ x = (star z ⬝ᵥ x) • z := by
  rw [vecMulVec_mulVec]
  funext i
  exact mul_comm (z i) _

private theorem value (z x : Fin n → ℂ) :
    quadForm (vecMulVec z (star z)) x = ‖star z ⬝ᵥ x‖ ^ 2 := by
  rw [quadForm, apply_signal, dotProduct_smul, smul_eq_mul, Matrix.star_dotProduct x z,
    star_def, mul_conj, ofReal_re, normSq_eq_norm_sq]

private theorem aligned_re (c : ℂ) : (c * conj (exp (c.arg * I))).re = ‖c‖ := by
  calc
    _ = ((‖c‖ : ℂ) * (exp (c.arg * I) * conj (exp (c.arg * I)))).re := by
      rw [← mul_assoc, norm_mul_exp_arg_mul_I]
    _ = ‖c‖ := by rw [mul_conj, normSq_eq_norm_sq, norm_exp_ofReal_mul_I]; simp

/-- **Exact alignment error.** For a unit-modulus signal `z` and any `x` of squared
Euclidean norm `n`, aligning `z` by the argument of the correlation gives squared error
twice the deficit of the correlation modulus from `n`, including at zero correlation. -/
theorem phase_alignment_error (hz : IsPhaseVector z) (hx : ∑ i, ‖x i‖ ^ 2 = (n : ℝ)) :
    ∑ i, ‖x i - exp ((star z ⬝ᵥ x).arg * I) * z i‖ ^ 2 = 2 * (n - ‖star z ⬝ᵥ x‖) := by
  let u := exp ((star z ⬝ᵥ x).arg * I)
  have hu : ‖u‖ = 1 := norm_exp_ofReal_mul_I _
  have cross : ∑ i, (x i * conj (u * z i)).re = ‖star z ⬝ᵥ x‖ := by
    rw [← Complex.re_sum, ← aligned_re (star z ⬝ᵥ x)]
    change _ = ((∑ i, conj (z i) * x i) * conj u).re
    rw [Finset.sum_mul]
    congr 1
    apply sum_congr rfl
    intro i _
    rw [map_mul]
    ring
  have term (i : Fin n) : ‖x i - u * z i‖ ^ 2 =
      ‖x i‖ ^ 2 + ‖z i‖ ^ 2 - 2 * (x i * conj (u * z i)).re := by
    rw [Complex.sq_norm, normSq_sub, normSq_eq_norm_sq, normSq_eq_norm_sq, norm_mul, hu, one_mul]
  change ∑ i, ‖x i - u * z i‖ ^ 2 = _
  simp_rw [term]
  rw [sum_sub_distrib, sum_add_distrib, ← mul_sum, cross, hx, energy hz]
  ring

private theorem corr_bound (hz : IsPhaseVector z) (hx : ∑ i, ‖x i‖ ^ 2 = (n : ℝ)) :
    ‖star z ⬝ᵥ x‖ ≤ n := by
  have h : 0 ≤ 2 * (n - ‖star z ⬝ᵥ x‖) := by
    rw [← phase_alignment_error hz hx]
    exact sum_nonneg fun _ _ => sq_nonneg _
  linarith

/-- **Rigidity on the sphere.** In the noiseless model, a vector of squared norm `n`
whose objective is at least that of the unit-modulus signal must be a phase multiple of it. -/
theorem noiseless_sphere_rigidity (hz : IsPhaseVector z) (hx : ∑ i, ‖x i‖ ^ 2 = (n : ℝ))
    (h : quadForm (vecMulVec z (star z)) z ≤ quadForm (vecMulVec z (star z)) x) :
    ∃ θ : ℝ, x = exp (θ * I) • z := by
  rw [value, value, self_corr hz, norm_natCast] at h
  have hle : (n : ℝ) ≤ ‖star z ⬝ᵥ x‖ := le_of_sq_le_sq h (norm_nonneg _)
  have he := phase_alignment_error hz hx
  rw [le_antisymm (corr_bound hz hx) hle, sub_self, mul_zero] at he
  refine ⟨(star z ⬝ᵥ x).arg, ?_⟩
  funext i
  have hi := (sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp he i (mem_univ i)
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hi))

/-- **Noiseless optimum.** For any phase vector, the signal is the unique optimum up to
phase of its noiseless measurement matrix, for every realization of the noise variables. -/
theorem noiseless_unique_optimum (hz : IsPhaseVector z) (ω : Fin n × Fin n × Fin 2 → ℝ) :
    IsUniqueOptimumUpToPhase (measurementMatrix z 0 ω) z := by
  simp only [measurementMatrix, ofReal_zero, zero_smul, add_zero]
  refine ⟨hz, fun y hy => ?_, fun y hy h => noiseless_sphere_rigidity hz (energy hy) h.ge⟩
  rw [value, value, self_corr hz, norm_natCast]
  exact pow_le_pow_left₀ (norm_nonneg _) (corr_bound hz (energy hy)) 2

private theorem normalize_signal {c : ℂ} (hz : IsPhaseVector z) (hc : c ≠ 0) :
    (fun i => if c * z i = 0 then (1 : ℂ) else c * z i / (‖c * z i‖ : ℂ)) =
      (c / (‖c‖ : ℂ)) • z := by
  funext i
  have hi : z i ≠ 0 := norm_ne_zero_iff.mp (by rw [hz i]; norm_num)
  rw [ite_eq_right (mul_ne_zero hc hi), norm_mul, hz i, mul_one, Pi.smul_apply, smul_eq_mul]
  ring

/-- **One-step recovery.** With a unit-modulus signal and nonzero initial correlation,
every trajectory of entrywise normalized power iteration for `zz*` equals the same phase
multiple of the signal at every positive time. In particular no choice at zero is used. -/
theorem noiseless_one_step (hz : IsPhaseVector z) (y : ℕ → Fin n → ℂ)
    (hc : star z ⬝ᵥ y 0 ≠ 0)
    (step : ∀ t i, y (t + 1) i =
      let a := (vecMulVec z (star z) *ᵥ y t) i
      if a = 0 then 1 else a / (‖a‖ : ℂ)) :
    ∀ t : ℕ, y (t + 1) = exp ((star z ⬝ᵥ y 0).arg * I) • z := by
  let c := star z ⬝ᵥ y 0
  let u := exp (c.arg * I)
  have hu : ‖u‖ = 1 := norm_exp_ofReal_mul_I _
  have hn : (n : ℂ) ≠ 0 := by
    have hn' : n ≠ 0 := by
      intro h
      subst n
      simp [dotProduct] at hc
    exact_mod_cast hn'
  have proj (t : ℕ) (ht : star z ⬝ᵥ y t ≠ 0) :
      y (t + 1) = ((star z ⬝ᵥ y t) / (‖star z ⬝ᵥ y t‖ : ℂ)) • z := by
    rw [← normalize_signal hz ht]
    funext i
    rw [step, apply_signal]
    rfl
  intro t
  induction t with
  | zero =>
    rw [proj 0 hc]
    have hnz : (‖c‖ : ℂ) ≠ 0 := ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hc)
    have he : c / (‖c‖ : ℂ) = u := (div_eq_iff hnz).mpr (by
      rw [mul_comm]; exact (norm_mul_exp_arg_mul_I c).symm)
    exact congrArg (fun w : ℂ => w • z) he
  | succ t ih =>
    have corr : star z ⬝ᵥ y (t + 1) = u * n := by
      rw [ih, dotProduct_smul, self_corr hz]
      rfl
    have hu' : u ≠ 0 := exp_ne_zero _
    rw [proj (t + 1) (by rw [corr]; exact mul_ne_zero hu' hn), corr, norm_mul, hu, one_mul,
      norm_natCast, ofReal_natCast, mul_div_cancel_right₀ _ hn]

/-- **Spectral start.** For a phase signal in any dimension, a trajectory obeying the
normalized power recurrence at noise level zero, starting on the sphere with objective
at least the signal's, is constant at a phase multiple of the signal. -/
theorem noiseless_spectral_trajectory (hz : IsPhaseVector z) (ω : Fin n × Fin n × Fin 2 → ℝ)
    (y : ℕ → Fin n → ℂ) (h0 : ∑ i, ‖y 0 i‖ ^ 2 = (n : ℝ))
    (hmax : quadForm (measurementMatrix z 0 ω) z ≤ quadForm (measurementMatrix z 0 ω) (y 0))
    (step : ∀ t i, y (t + 1) i =
      let a := (measurementMatrix z 0 ω *ᵥ y t) i
      if a = 0 then 1 else a / (‖a‖ : ℂ)) :
    ∃ θ : ℝ, ∀ t, y t = exp (θ * I) • z := by
  simp only [measurementMatrix, ofReal_zero, zero_smul, add_zero] at hmax step
  obtain ⟨θ, hθ⟩ := noiseless_sphere_rigidity hz h0 hmax
  refine ⟨θ, fun t => ?_⟩
  by_cases hn : n = 0
  · subst n
    exact Subsingleton.elim _ _
  let u := exp (θ * I)
  have hu : ‖u‖ = 1 := norm_exp_ofReal_mul_I _
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn
  induction t with
  | zero => exact hθ
  | succ t ih =>
    have hx : vecMulVec z (star z) *ᵥ y t = (u * n) • z := by
      rw [apply_signal, ih, dotProduct_smul, self_corr hz]
      rfl
    have hp := normalize_signal hz (mul_ne_zero (show u ≠ 0 from exp_ne_zero _) hn')
    rw [norm_mul, hu, one_mul, norm_natCast, ofReal_natCast, mul_div_cancel_right₀ _ hn'] at hp
    funext i
    rw [step, hx]
    exact congrFun hp i

end MathlibExt.Probability.AngularSynchronizationShared
