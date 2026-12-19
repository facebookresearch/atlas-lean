/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.InnerProductSpace.SphereAcceleration
import Mathlib.Analysis.InnerProductSpace.PiL2

open SphereAcceleration Set MathlibExt.Analysis.InnerProductSpace.NormDerivative
open scoped ContDiff RealInnerProductSpace

private abbrev P := EuclideanSpace ℝ (Fin 2)
private noncomputable abbrev p : P := EuclideanSpace.single 0 1
private noncomputable abbrev e : P := EuclideanSpace.single 1 1

private lemma hp : ‖p‖ = 1 := by simp [p, PiLp.norm_single]
private lemma he : ‖e‖ = 1 := by simp [e, PiLp.norm_single]
private lemma hpe : ⟪p, e⟫ = 0 := by
  simp [p, e, EuclideanSpace.inner_single_right]

-- The textbook conclusion uses *only* differentiability, not existence of acceleration.
example {n : ℕ} (c : ℝ → EuclideanSpace ℝ (Fin n)) (hd : Differentiable ℝ c)
    (hs : ∀ t, ‖c t‖ = 1) (t : ℝ) : ⟪deriv c t, c t⟫ = 0 := by
  rw [real_inner_comm]
  exact re_inner_self_deriv_eq_zero_of_forall_norm_eq_one
    (K := ℝ) hd hs t

-- At speed two the radial component of acceleration is minus four.
example (c : ℝ → P) (hd : Differentiable ℝ c) (hs : ∀ t, ‖c t‖ = 1)
    (ha : DifferentiableAt ℝ (deriv c) 0) (hv : ‖deriv c 0‖ = 2) :
    ⟪c 0, deriv (deriv c) 0⟫ = -4 := by
  rw [(derivative_constraints hd hs ha).2, hv]; norm_num

-- Stationary does not imply zero acceleration: the tangent vector e is realizable.
example : ∃ c : ℝ → P, ContDiff ℝ ∞ c ∧ (∀ t, ‖c t‖ = 1) ∧ c 0 = p ∧ deriv c 0 = 0 ∧
    deriv (deriv c) 0 = e := (exists_curve_iff hp).mpr ⟨by simp, by simp [hpe]⟩

-- At nonzero speed, an additional tangential acceleration is also realizable.
example : ∃ c : ℝ → P, ContDiff ℝ ∞ c ∧ (∀ t, ‖c t‖ = 1) ∧ c 0 = p ∧ deriv c 0 = e ∧
    deriv (deriv c) 0 = -p + (2 : ℝ) • e := by
  refine (exists_curve_iff hp).mpr ⟨hpe, ?_⟩
  rw [inner_add_right, inner_neg_right, real_inner_smul_right, hpe, real_inner_self_eq_norm_sq,
    hp, he]; norm_num

-- An outward acceleration at a stationary point is impossible.
example : ¬ ∃ c : ℝ → P, ContDiff ℝ ∞ c ∧ (∀ t, ‖c t‖ = 1) ∧ c 0 = p ∧ deriv c 0 = 0 ∧
    deriv (deriv c) 0 = p := by
  intro h
  have H := ((exists_curve_iff hp).mp h).2
  change ⟪p, p⟫ = -‖(0 : P)‖ ^ 2 at H
  rw [real_inner_self_eq_norm_sq, hp, norm_zero] at H; norm_num at H

-- The lower bound is attained for a nonzero prescribed velocity, not merely an infimum.
example : IsLeast {r : ℝ | ∃ c : ℝ → P, ContDiff ℝ ∞ c ∧ (∀ t, ‖c t‖ = 1) ∧
    c 0 = p ∧ deriv c 0 = (2 : ℝ) • e ∧ ‖deriv (deriv c) 0‖ = r} 4 := by
  have hv : ⟪p, (2 : ℝ) • e⟫ = 0 := by rw [real_inner_smul_right, hpe, mul_zero]
  have H := least_acceleration_norm hp hv
  norm_num [norm_smul, he] at H; exact H
