/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.Hyperbolic.CausalEigenvector

/-!
# Tests for the causal eigenvector of a positive Lorentz map
-/

open MathlibExt.Hyperbolic

-- Every element of the positive Lorentz group has a future causal eigenvector with positive
-- eigenvalue.
example (n : ℕ) (g : Minkowski n ≃ₗ[ℝ] Minkowski n) (hg : g ∈ positiveLorentzGroup n) :
    ∃ (v : Minkowski n) (μ : ℝ), 0 < μ ∧ (IsFutureTimelike v ∨ (IsLightlike v ∧ 0 < v.1)) ∧
      g v = μ • v :=
  (mem_positiveLorentzGroup.mp hg).exists_causal_eigenvector

-- `-id` is a (negative) Lorentz map whose time-like vector `(1, 0)` has eigenvalue `-1`: the
-- positivity of the eigenvalue in `eigenvalue_eq_one_of_isTimelike` cannot be dropped.
example (n : ℕ) : IsLorentzMap (fun v : Minkowski n => -v) ∧
    (fun v : Minkowski n => -v) (1, 0) = (-1 : ℝ) • (1, 0) := by
  refine ⟨fun x y => ?_, by simp⟩
  change lorentzForm (-x) (-y) = _
  rw [map_neg, map_neg, LinearMap.neg_apply, neg_neg]

-- A positive eigenvalue of a time-like eigenvector of a Lorentz map is `1`.
example (n : ℕ) (f : Minkowski n → Minkowski n) (hf : IsLorentzMap f) (v : Minkowski n)
    (hv : IsFutureTimelike v) (μ : ℝ) (hμ : 0 < μ) (h : f v = μ • v) : f v = v := by
  rw [h, hf.eigenvalue_eq_one_of_isTimelike hv.1 hμ h, one_smul]

-- Positive Lorentz maps preserve future light-like vectors.
example (n : ℕ) (g : Minkowski n ≃ₗ[ℝ] Minkowski n) (hg : g ∈ positiveLorentzGroup n)
    (v : Minkowski n) (hv : IsLightlike v) (hv1 : 0 < v.1) : IsLightlike (g v) ∧ 0 < (g v).1 :=
  (mem_positiveLorentzGroup.mp hg).isLightlike_apply hv hv1

-- The space part of a light-like vector has the norm of its time coordinate.
example (n : ℕ) (v : Minkowski n) (hv : IsLightlike v) : ‖v.2‖ ^ 2 = v.1 ^ 2 := by
  rw [hv.norm_snd, sq_abs]

-- Two future light-like vectors with Lorentz product zero lie on the same light ray.
example (n : ℕ) (v u : Minkowski n) (hv : IsLightlike v) (hv1 : 0 < v.1) (hu : IsLightlike u)
    (hu1 : 0 < u.1) (h : lorentzForm v u = 0) : u.1 • v = v.1 • u := by
  obtain ⟨t, -, rfl⟩ := IsLightlike.exists_pos_smul_eq_of_lorentzForm_eq_zero hv hv1 hu hu1 h
  rw [Prod.smul_fst, smul_eq_mul, mul_comm, mul_smul, smul_comm]

-- In dimension `0` there are no nonzero light-like vectors, so every positive Lorentz map fixes
-- a future time-like vector.
example (f : Minkowski 0 → Minkowski 0) (hf : IsPositiveLorentzMap f) :
    ∃ v, IsFutureTimelike v ∧ f v = v := by
  rcases hf.exists_fixed_or_lightlike_eigenvector with h | ⟨v, μ, -, hv, hv1, -⟩
  · exact h
  · exfalso
    have h0 : v.2 = 0 := Subsingleton.elim _ _
    have := (isLightlike_iff v).mp hv
    rw [h0, norm_zero] at this
    nlinarith

-- A positive Lorentz linear map has a positive eigenvalue.
example (n : ℕ) (L : Minkowski n →ₗ[ℝ] Minkowski n) (hL : IsPositiveLorentzMap L) :
    ∃ μ : ℝ, 0 < μ ∧ Module.End.HasEigenvalue L μ :=
  hL.exists_hasEigenvalue
