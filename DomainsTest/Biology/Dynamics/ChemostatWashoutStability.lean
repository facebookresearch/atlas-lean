/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Dynamics.ChemostatWashoutStability
import Domains.Biology.Dynamics.PlanarStability
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Tests for the chemostat washout linearization and decay

Compute the two Jacobian columns from the balances along the coordinate lines.
Check the spectrum, trace and determinant above the threshold and the zero eigenvalue
at equality. An explicit solution with zero biomass checks the maximum-norm decay.
-/

open Matrix Real
open Domains.Biology.Dynamics.Chemostat
open MathlibExt.Biology.Dynamics.MichaelisMenten (mmRate mmRate_michaelisConstant)
open MathlibExt.Biology.Dynamics.PlanarStability (isHurwitz_iff_trace_neg_and_det_pos)

namespace DomainsTest.Biology.Dynamics.Chemostat

private lemma critical_rate : mmRate 4 1 1 = 2 := by
  rw [mmRate_michaelisConstant (by norm_num : (1 : ℝ) ≠ 0)]
  norm_num

-- Vary biomass at fixed substrate. The substrate derivative has the negative yield factor.
example : HasDerivAt (fun u : ℝ ↦ vectorField (mmRate 4 1) 3 1 2 ![u, 1]) ![-1, -1] 0 := by
  refine hasDerivAt_pi.2 fun i ↦ ?_
  fin_cases i
  · change HasDerivAt (fun u ↦ vectorField (mmRate 4 1) 3 1 2 ![u, 1] 0) (-1) 0
    have heq : (fun u ↦ vectorField (mmRate 4 1) 3 1 2 ![u, 1] 0) = fun u ↦ -u := by
      ext u
      norm_num [critical_rate]
    rw [heq]
    exact hasDerivAt_neg _
  · change HasDerivAt (fun u ↦ vectorField (mmRate 4 1) 3 1 2 ![u, 1] 1) (-1) 0
    have heq : (fun u ↦ vectorField (mmRate 4 1) 3 1 2 ![u, 1] 1) = fun u ↦ -u := by
      ext u
      simp [critical_rate]
    rw [heq]
    exact hasDerivAt_neg _

-- Vary substrate at zero biomass. Growth drops out, irrespective of the rate away from washout.
example : HasDerivAt (fun u : ℝ ↦ vectorField (mmRate 4 1) 3 1 2 ![0, 1 + u]) ![0, -3] 0 := by
  refine hasDerivAt_pi.2 fun i ↦ ?_
  fin_cases i
  · simpa using hasDerivAt_const (0 : ℝ) (0 : ℝ)
  · change HasDerivAt (fun u ↦ vectorField (mmRate 4 1) 3 1 2 ![0, 1 + u] 1) (-3) 0
    have heq : (fun u ↦ vectorField (mmRate 4 1) 3 1 2 ![0, 1 + u] 1) = fun u ↦ -3 * u := by
      ext u
      simp
    rw [heq]
    simpa using (hasDerivAt_id (0 : ℝ)).const_mul (-3)

example :
    let J : Matrix (Fin 2) (Fin 2) ℝ := !![-1, 0; -1, -3]
    J.trace = -4 ∧ J.det = 3 ∧ J.IsHurwitz ∧
      ∀ z : ℂ, z ∈ spectrum ℂ (J.map (algebraMap ℝ ℂ)) ↔ z = -1 ∨ z = -3 := by
  intro J
  have hτ : J.trace = -4 := by norm_num [J, trace_fin_two]
  have hΔ : J.det = 3 := by norm_num [J, det_fin_two]
  refine ⟨hτ, hΔ, (isHurwitz_iff_trace_neg_and_det_pos J).2 (by norm_num [hτ, hΔ]), fun z ↦ ?_⟩
  rw [spectrum.mem_iff, isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not]
  have hdet : (algebraMap ℂ (Matrix (Fin 2) (Fin 2) ℂ) z - J.map (algebraMap ℝ ℂ)).det =
      (z - (-1)) * (z - (-3)) := by
    norm_num [J, Algebra.algebraMap_eq_smul_one, det_fin_two, Matrix.sub_apply, smul_apply,
      Matrix.one_apply]
  rw [hdet, mul_eq_zero, sub_eq_zero, sub_eq_zero]

-- At the critical rate the zero eigenvalue is present and the determinant vanishes.
example :
    let J : Matrix (Fin 2) (Fin 2) ℝ := !![0, 0; -1, -2]
    J.det = 0 ∧ (0 : ℂ) ∈ spectrum ℂ (J.map (algebraMap ℝ ℂ)) ∧ ¬ J.IsHurwitz := by
  intro J
  have hΔ : J.det = 0 := by norm_num [J, det_fin_two]
  refine ⟨hΔ, ?_, ?_⟩
  · rw [spectrum.mem_iff, isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not]
    norm_num [J, det_fin_two, Matrix.sub_apply]
  · intro h
    exact (lt_irrefl (0 : ℝ)) (hΔ ▸ ((isHurwitz_iff_trace_neg_and_det_pos J).1 h).2)

-- For either sign of the initial displacement, the biomass-free solution decays exactly.
example (u : ℝ) :
    let x : ℝ → Fin 2 → ℝ := fun t ↦ ![0, 1 + u * exp (-3 * t)]
    (∀ t, HasDerivAt x (vectorField (mmRate 4 1) 3 1 2 (x t)) t) ∧
      ∀ t, ‖x t - ![0, 1]‖ = |u| * exp (-3 * t) := by
  intro x
  constructor
  · intro t
    refine hasDerivAt_pi.2 fun i ↦ ?_
    fin_cases i
    · simpa [x] using hasDerivAt_const t (0 : ℝ)
    · change HasDerivAt (fun t ↦ x t 1) (vectorField (mmRate 4 1) 3 1 2 (x t) 1) t
      have hd := ((((hasDerivAt_id t).const_mul (-3 : ℝ)).exp.const_mul u).const_add 1)
      refine hd.congr_deriv ?_
      simp [x]
      ring
  · intro t
    let v : Fin 2 → ℝ := x t - ![0, 1]
    change ‖v‖ = |u| * exp (-3 * t)
    have hcoord : v 1 = u * exp (-3 * t) := by simp [v, x]
    have habs : ‖v 1‖ = |u| * exp (-3 * t) := by
      rw [hcoord, Real.norm_eq_abs, abs_mul, abs_of_pos (exp_pos _)]
    apply le_antisymm
    · refine (pi_norm_le_iff_of_nonempty v).2 fun i ↦ ?_
      fin_cases i
      · simp [v, x, mul_nonneg (abs_nonneg u) (exp_pos _).le]
      · exact habs.le
    · rw [← habs]
      exact norm_le_pi_norm v 1

-- A client recovers the numerical Jacobian and the conditional decay constants.
example :
    let F := vectorField (mmRate 4 1) 3 1 2
    let w : Fin 2 → ℝ := ![0, 1]
    let J : Matrix (Fin 2) (Fin 2) ℝ := !![-1, 0; -1, -3]
    HasFDerivAt F (LinearMap.toContinuousLinearMap (Matrix.toLin' J)) w ∧
      ∃ δ C α : ℝ, 0 < δ ∧ 0 < C ∧ 0 < α ∧ ∀ x : ℝ → Fin 2 → ℝ,
        (∀ t, 0 ≤ t → HasDerivAt x (F (x t)) t) → ‖x 0 - w‖ < δ →
          ∀ t, 0 ≤ t → ‖x t - w‖ ≤ C * exp (-(α * t)) * ‖x 0 - w‖ := by
  intro F w J
  have h := washout_linearization_and_exponential_decay (μm := 4) (Ks := 1) (D := 3) (Sf := 1)
    (y := 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hd : mmRate 4 1 1 < 3 := by rw [critical_rate]; norm_num
  refine ⟨?_, (h.2.2.1 hd).2.2.2.2⟩
  norm_num [F, w, J, critical_rate] at h ⊢
  exact h.1

end DomainsTest.Biology.Dynamics.Chemostat
