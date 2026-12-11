/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Physiology.HuxleyMomentEquations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Tests of the Huxley moment equations

The example in `DomainsTest.Biology.Physiology.HuxleyMomentEquations` uses velocity `2`, zero
binding and unbinding rate `3`. It derives total-moment decay at order zero and combines orders zero
and one to show that the centroid has velocity `-2` when the total moment is nonzero.
It assumes time and spatial differentiability, the kinetic equation, integrability of both
moments and their weighted time and spatial derivatives, derivative interchange for both
moments, and zero endpoint limits at both orders. Constant loss is integrable by the moment
hypotheses, which also supply the previous moment needed at order one.

## Main results

The example proves total-moment decay and nonzero centroid transport together.

Source: G. M. Donovan, "Generalized distribution-moment approximation for kinetic theories
of muscular contraction", Mathematical Biosciences 329 (2020), 108455,
https://doi.org/10.1016/j.mbs.2020.108455, p. 2, §2.1 equation (1) and §2.2 equations (2)–(4).
-/

namespace DomainsTest.Biology.Physiology.HuxleyMomentEquations

open MeasureTheory Filter Topology Domains.Biology.Physiology.HuxleyMoments
  WantedExt.Biology.HuxleyMomentEquationsWanted

example (n : ℝ → ℝ → ℝ) (t : ℝ)
    (hn_time : ∀ x, DifferentiableAt ℝ (n x) t)
    (hn_space : ∀ x, DifferentiableAt ℝ (fun y => n y t) x)
    (hkinetics : ∀ x, deriv (n x) t - 2 * deriv (fun y => n y t) x = -3 * n x t)
    (hmass : Integrable (fun x : ℝ => n x t))
    (hfirst : Integrable (fun x : ℝ => x * n x t))
    (htime_zero : Integrable (fun x : ℝ => deriv (n x) t))
    (htime_one : Integrable (fun x : ℝ => x * deriv (n x) t))
    (hspace_zero : Integrable (fun x : ℝ => deriv (fun y => n y t) x))
    (hspace_one : Integrable (fun x : ℝ => x * deriv (fun y => n y t) x))
    (hinterchange_zero : HasDerivAt (rawMoment n 0) (∫ x : ℝ, deriv (n x) t) t)
    (hinterchange_one : HasDerivAt (rawMoment n 1) (∫ x : ℝ, x * deriv (n x) t) t)
    (h_bot_zero : Tendsto (fun x : ℝ => n x t) atBot (𝓝 0))
    (h_top_zero : Tendsto (fun x : ℝ => n x t) atTop (𝓝 0))
    (h_bot_one : Tendsto (fun x : ℝ => x * n x t) atBot (𝓝 0))
    (h_top_one : Tendsto (fun x : ℝ => x * n x t) atTop (𝓝 0))
    (hmass_ne : rawMoment n 0 t ≠ 0) :
    HasDerivAt (rawMoment n 0) (-3 * rawMoment n 0 t) t ∧
      HasDerivAt (fun s => rawMoment n 1 s / rawMoment n 0 s) (-2) t := by
  have hmass_eq := moment_equation n (fun _ => 2) (fun _ => 0) (fun _ => 3) 0 t
    (fun _ => le_rfl) (by intro x; norm_num) hn_time hn_space
    (by simpa using hkinetics) (by simpa using hmass) (by simp) (by simp)
    (by simpa using htime_zero) (by simpa using hspace_zero)
    (by simpa [mul_comm] using hmass.const_mul (3 : ℝ))
    (by simpa using hinterchange_zero)
    (by simpa using h_bot_zero) (by simpa using h_top_zero)
  have hmass_deriv : deriv (rawMoment n 0) t = -3 * rawMoment n 0 t := by
    simpa [bindingMoment, rawMoment, integral_const_mul] using hmass_eq
  have hzero : HasDerivAt (rawMoment n 0) (-3 * rawMoment n 0 t) t := by
    simpa only [hmass_deriv] using hinterchange_zero.differentiableAt.hasDerivAt
  have h := moment_equation n (fun _ => 2) (fun _ => 0) (fun _ => 3) 1 t
    (fun _ => le_rfl) (by intro x; norm_num) hn_time hn_space
    (by simpa using hkinetics) (by simpa using hfirst) (by intro _; simpa using hmass)
    (by simp) (by simpa using htime_one) (by simpa using hspace_one)
    (by simpa [mul_comm, mul_left_comm, mul_assoc] using hfirst.const_mul (3 : ℝ))
    (by simpa using hinterchange_one) (by simpa using h_bot_one) (by simpa using h_top_one)
  have hloss : (∫ x : ℝ, x ^ 1 * ((0 : ℝ) + 3) * n x t) =
      3 * rawMoment n 1 t := by
    calc
      _ = ∫ x : ℝ, 3 * (x ^ 1 * n x t) :=
        integral_congr_ae (Eventually.of_forall (fun x => by ring))
      _ = _ := by rw [integral_const_mul]; rfl
  have hbalance : deriv (rawMoment n 1) t + 2 * rawMoment n 0 t =
      -3 * rawMoment n 1 t := by
    simpa only [Nat.cast_one, Nat.sub_self, mul_one, hloss, bindingMoment, mul_zero,
      integral_zero, zero_sub, neg_mul] using h
  have hd : deriv (rawMoment n 1) t = -2 * rawMoment n 0 t - 3 * rawMoment n 1 t := by
    calc
      _ = -3 * rawMoment n 1 t - 2 * rawMoment n 0 t := eq_sub_of_add_eq hbalance
      _ = _ := by ring
  have hone : HasDerivAt (rawMoment n 1)
      (-2 * rawMoment n 0 t - 3 * rawMoment n 1 t) t := by
    simpa only [hd] using hinterchange_one.differentiableAt.hasDerivAt
  refine ⟨hzero, ?_⟩
  convert hone.div hzero hmass_ne using 1
  field_simp
  ring

end DomainsTest.Biology.Physiology.HuxleyMomentEquations
