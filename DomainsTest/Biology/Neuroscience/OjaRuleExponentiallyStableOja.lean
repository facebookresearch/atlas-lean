/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Neuroscience.OjaRuleExponentiallyStableOja
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Tests for the exponential stability of the principal eigenvector under Oja's rule

For `C = diag(2, 1)`, with top eigenvalue `2` and unit eigenvector `(1, 0)`:

* the hypotheses of the theorem hold;
* the solution starting at `(1, 1)` converges to `(1, 0)`, so after some time `T` it is within
  the theorem's `δ` of `(1, 0)`, and from then on its distance to `(1, 0)` decays exponentially;
* likewise for the solution starting at `(-1, -1)` and the point `(-1, 0)`.
-/

namespace DomainsTest.Biology.Neuroscience.OjaRuleExponentiallyStableOja

open WantedExt.Biology.Neuroscience.OjaRuleWanted
open Domains.Biology.Neuroscience.OjaRuleExponentiallyStableOja
open Matrix Filter Topology

private def covariance : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![2, 1]
private def principal : Fin 2 → ℝ := ![1, 0]

private theorem covariance_posSemidef : covariance.PosSemidef := by
  apply posSemidef_diagonal_iff.mpr
  intro i
  fin_cases i <;> norm_num

private theorem principal_top : IsTopEigenvector covariance 2 principal := by
  refine ⟨by norm_num, ?_, ?_, ?_, ?_⟩
  · ext i
    fin_cases i <;> norm_num [covariance, principal, mulVec_diagonal]
  · norm_num [principal, dotProduct, Fin.sum_univ_two]
  · intro v hv
    have h1 := congrFun hv 1
    have hv1 : v 1 = 0 := by
      norm_num [covariance, mulVec_diagonal, Pi.smul_apply, smul_eq_mul] at h1
      linarith
    refine ⟨v 0, ?_⟩
    ext i
    fin_cases i <;> simp [principal, hv1]
  · intro mu v hne hv
    have h0 := congrFun hv 0
    have h1 := congrFun hv 1
    simp only [covariance, mulVec_diagonal, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Pi.smul_apply, smul_eq_mul, one_mul] at h0 h1
    by_cases hv0 : v 0 = 0
    · have hv1 : v 1 ≠ 0 := by
        intro hv1
        apply hne
        ext i
        fin_cases i <;> simp [hv0, hv1]
      have : mu = 1 := by
        exact sub_eq_zero.mp ((mul_eq_zero.mp
          (by nlinarith [h1] : (mu - 1) * v 1 = 0)).resolve_right hv1)
      linarith
    · have : mu = 2 := by
        exact sub_eq_zero.mp ((mul_eq_zero.mp
          (by nlinarith [h0] : (mu - 2) * v 0 = 0)).resolve_right hv0)
      linarith

-- `e^{4t} + e^{2t} - 1`.
private noncomputable def denominator (t : ℝ) : ℝ :=
  Real.exp (4 * t) + Real.exp (2 * t) - 1

-- The solution starting at `(1, 1)`: `(e^{2t}, e^t) / √(e^{4t} + e^{2t} - 1)`.
private noncomputable def positivePath (t : ℝ) : Fin 2 → ℝ :=
  ![Real.exp (2 * t) / Real.sqrt (denominator t),
    Real.exp t / Real.sqrt (denominator t)]

private theorem denominator_pos (t : ℝ) (ht : 0 ≤ t) : 0 < denominator t := by
  have h2 : 1 ≤ Real.exp (2 * t) := Real.one_le_exp_iff.mpr (by linarith)
  have h4 : 1 ≤ Real.exp (4 * t) := Real.one_le_exp_iff.mpr (by linarith)
  dsimp [denominator]
  linarith

private theorem positivePath_solves : IsOjaSolution covariance positivePath := by
  intro t ht
  have hden := denominator_pos t ht
  have hs : Real.sqrt (denominator t) ≠ 0 := (Real.sqrt_pos.mpr hden).ne'
  have he2 : HasDerivAt (fun s : ℝ => Real.exp (2 * s)) (2 * Real.exp (2 * t)) t := by
    simpa [mul_comm] using ((hasDerivAt_id t).const_mul 2).exp
  have he4 : HasDerivAt (fun s : ℝ => Real.exp (4 * s)) (4 * Real.exp (4 * t)) t := by
    simpa [mul_comm] using ((hasDerivAt_id t).const_mul 4).exp
  have hd : HasDerivAt denominator (4 * Real.exp (4 * t) + 2 * Real.exp (2 * t)) t :=
    (he4.add he2).sub_const 1
  have hsqrt := hd.sqrt hden.ne'
  have hpow2 : (Real.exp t) ^ 2 = Real.exp (2 * t) := by
    rw [← Real.exp_nat_mul]; norm_num
  have hpow4 : (Real.exp (2 * t)) ^ 2 = Real.exp (4 * t) := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i
  · convert he2.div hsqrt hs using 1
    · ext s; simp [positivePath]
    · simp [ojaField, positivePath, covariance, mulVec_diagonal,
        dotProduct, Fin.sum_univ_two]
      field_simp
      simp only [hpow2, hpow4, denominator, mul_comm t (4 : ℝ)]
      ring
  · convert (Real.hasDerivAt_exp t).div hsqrt hs using 1
    · ext s; simp [positivePath]
    · simp [ojaField, positivePath, covariance, mulVec_diagonal,
        dotProduct, Fin.sum_univ_two]
      field_simp
      simp only [hpow2, hpow4, denominator, mul_comm t (4 : ℝ)]
      ring

private theorem negativePath_solves : IsOjaSolution covariance (fun t => -positivePath t) := by
  intro t ht
  convert (positivePath_solves t ht).neg using 1
  ext i
  simp only [ojaField, mulVec_neg, neg_dotProduct, dotProduct_neg, neg_neg,
    Pi.neg_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

-- A solution shifted in time is a solution.
private theorem shift_solves {z : ℝ → Fin 2 → ℝ} (hz : IsOjaSolution covariance z) {T : ℝ}
    (hT : 0 ≤ T) : IsOjaSolution covariance (fun t => z (t + T)) := fun t ht =>
  (hz (t + T) (by linarith)).comp_add_const t T

-- After some time `T`, the distance of the solution from `(1, 0)` decays exponentially.
example : ∃ K > 0, ∃ κ > 0, ∃ T ≥ 0, ∀ t, 0 ≤ t →
    ‖positivePath (t + T) - principal‖ ≤
      K * Real.exp (-κ * t) * ‖positivePath T - principal‖ := by
  obtain ⟨δ, hδ, K, hK, κ, hκ, hdec⟩ :=
    exponentially_stable_oja covariance_posSemidef principal_top
  have hlim : Tendsto positivePath atTop (𝓝 principal) := by
    apply (tendsto_oja covariance_posSemidef principal_top positivePath_solves).1
    norm_num [positivePath, denominator, principal, dotProduct, Fin.sum_univ_two]
  obtain ⟨T, hT0, hT⟩ :=
    ((eventually_ge_atTop 0).and (hlim.eventually (Metric.ball_mem_nhds principal hδ))).exists
  refine ⟨K, hK, κ, hκ, T, hT0, fun t ht => ?_⟩
  have h := (hdec _ (shift_solves positivePath_solves hT0)).1
    (by simpa [Metric.mem_ball, dist_eq_norm] using hT) t ht
  simpa using h

-- Likewise for the solution starting at `(-1, -1)` and the point `(-1, 0)`.
example : ∃ K > 0, ∃ κ > 0, ∃ T ≥ 0, ∀ t, 0 ≤ t →
    ‖-positivePath (t + T) + principal‖ ≤
      K * Real.exp (-κ * t) * ‖-positivePath T + principal‖ := by
  obtain ⟨δ, hδ, K, hK, κ, hκ, hdec⟩ :=
    exponentially_stable_oja covariance_posSemidef principal_top
  have hlim : Tendsto (fun t => -positivePath t) atTop (𝓝 (-principal)) := by
    apply (tendsto_oja covariance_posSemidef principal_top negativePath_solves).2
    norm_num [positivePath, denominator, principal, dotProduct, Fin.sum_univ_two]
  obtain ⟨T, hT0, hT⟩ :=
    ((eventually_ge_atTop 0).and (hlim.eventually (Metric.ball_mem_nhds (-principal) hδ))).exists
  refine ⟨K, hK, κ, hκ, T, hT0, fun t ht => ?_⟩
  have h := (hdec _ (shift_solves negativePath_solves hT0)).2
    (by simpa [Metric.mem_ball, dist_eq_norm, sub_neg_eq_add] using hT) t ht
  simpa using h

end DomainsTest.Biology.Neuroscience.OjaRuleExponentiallyStableOja
