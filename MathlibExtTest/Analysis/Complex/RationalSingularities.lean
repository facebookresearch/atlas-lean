/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.Complex.RationalSingularities
import Mathlib.Tactic.Ring

open Filter Bornology Polynomial
open scoped Topology

-- Cancellation matters: the displayed quotient is 0/0 at one, but reduces to X + 1.
example : let X := (RatFunc.X : RatFunc ℂ)
    let r := (X ^ 2 - 1) / (X - 1)
    (∃ v : ℂ, Tendsto (fun w => r.eval (RingHom.id ℂ) w) (𝓝[≠] 1) (𝓝 v)) ∧
      r.eval (RingHom.id ℂ) 1 = 2 := by
  let x := (RatFunc.X : RatFunc ℂ)
  have hx : x - 1 ≠ 0 := sub_ne_zero.mpr (by
    intro h
    have hpoly : (Polynomial.X : ℂ[X]) = 1 := by simpa [x] using congrArg RatFunc.num h
    have := congrArg (Polynomial.eval (0 : ℂ)) hpoly
    simp at this)
  have hr : (x ^ 2 - 1) / (x - 1) = x + 1 := (div_eq_iff hx).mpr (by ring)
  change (∃ _, _) ∧ ((x ^ 2 - 1) / (x - 1)).eval (RingHom.id ℂ) 1 = 2
  rw [hr]
  have heq : x + 1 = algebraMap ℂ[X] (RatFunc ℂ) (Polynomial.X + 1) := by simp [x]
  rw [heq]
  constructor
  · apply (RatFunc.exists_limit_eval_iff_exists_regular_quotient _ _).mpr
    exact ⟨Polynomial.X + 1, 1, by simp, by simp⟩
  · rw [RatFunc.eval_algebraMap, Algebra.algebraMap_self_apply, Polynomial.eval₂_id,
      Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
    norm_num

-- At zero the reciprocal has a genuine pole: its totalized value is not a finite limit.
example : let r := (RatFunc.X : RatFunc ℂ)⁻¹
    Tendsto (fun w => r.eval (RingHom.id ℂ) w) (𝓝[≠] 0) (cobounded ℂ) ∧
    ¬ ∃ v : ℂ, Tendsto (fun w => r.eval (RingHom.id ℂ) w) (𝓝[≠] 0) (𝓝 v) := by
  let r := (RatFunc.X : RatFunc ℂ)⁻¹
  have hx : (RatFunc.X : RatFunc ℂ) ≠ 0 := RatFunc.X_ne_zero
  have hdiv : Polynomial.X ∣ r.denom := by
    simpa [r] using (RatFunc.associated_denom_inv hx).symm.dvd
  obtain ⟨p, hp⟩ := hdiv
  have hz : r.denom.eval 0 = 0 := by simp [hp]
  rcases r.analyticAt_eval_or_pole 0 with ⟨h, _⟩ | ⟨_, ht⟩
  · exact False.elim (h hz)
  · refine ⟨ht, ?_⟩
    rintro ⟨v, hv⟩
    exact hv.not_tendsto (Metric.disjoint_nhds_cobounded v) ht

-- Positive degree supplies the missing condition at infinity for the polynomial X itself.
example : Tendsto (fun w => ‖(RatFunc.X : RatFunc ℂ).eval (RingHom.id ℂ) w‖)
    (cobounded ℂ) atTop := by
  apply ((RatFunc.exists_nonconstant_polynomial_iff_limits _).mp ?_).2
  exact ⟨Polynomial.X, by simp, by simp⟩

-- The constant polynomial has no finite singularity but fails the pole-at-infinity test.
example : ¬ ∃ p : ℂ[X], 0 < p.natDegree ∧ (1 : RatFunc ℂ) = algebraMap ℂ[X] (RatFunc ℂ) p := by
  rw [RatFunc.exists_nonconstant_polynomial_iff_limits]
  rintro ⟨_, hh⟩
  simp only [RatFunc.eval_one, norm_one] at hh
  exact (not_tendsto_const_atTop _ _) hh
