/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import PhyslibExt.Relativity.NegativeKillingEnergy

/-!
# Tests for negative Killing energy where the Killing field is spacelike
-/

namespace MathlibExtTest.Physics.NegativeKillingEnergy

open MathlibExt.Hyperbolic
open MathlibExt.Physics

-- A purely spatial unit vector is spacelike, so some future timelike `p` has negative energy.
example (n : ℕ) (hdim : 1 ≤ n) (v : EuclideanSpace ℝ (Fin n)) (hv : ‖v‖ = 1) :
    ∃ p : Minkowski n, IsFutureTimelike p ∧ -(lorentzForm p (0, v)) < 0 := by
  obtain ⟨h1, _, _⟩ := negativeKillingEnergy n hdim (0, v)
  have hξ : IsSpacelike ((0, v) : Minkowski n) := by
    rw [IsSpacelike, lorentzForm_self, hv]
    norm_num
  obtain ⟨p, hp, hE⟩ := h1 hξ
  exact ⟨p, hp, hE⟩

-- The time axis is future timelike, so every nonzero future causal `p` has positive energy.
-- Here `p = (2, v)` is timelike with a nonzero spatial part.
example (n : ℕ) (hdim : 1 ≤ n) (v : EuclideanSpace ℝ (Fin n)) (hv : ‖v‖ = 1) :
    (0 : ℝ) < -(lorentzForm ((2, v) : Minkowski n) (1, 0)) := by
  obtain ⟨_, h2, _⟩ := negativeKillingEnergy n hdim ((1, 0) : Minkowski n)
  have hξ : IsFutureTimelike ((1, 0) : Minkowski n) := by
    rw [isFutureTimelike_iff]
    simp
  have hp0 : ((2, v) : Minkowski n) ≠ 0 := by
    intro h
    have h1 := congrArg Prod.fst h
    simp at h1
  have hfc : lorentzForm ((2, v) : Minkowski n) (2, v) ≤ 0 ∧ (0 : ℝ) ≤ ((2, v) : Minkowski n).1 := by
    constructor
    · rw [lorentzForm_self, hv]
      norm_num
    · simp
  exact h2 hξ _ hp0 hfc

-- The time axis is future timelike, so a future null `p` also has positive energy.
-- Here `p = (1, v)` is null: the boundary case of the future causal hypothesis.
example (n : ℕ) (hdim : 1 ≤ n) (v : EuclideanSpace ℝ (Fin n)) (hv : ‖v‖ = 1) :
    (0 : ℝ) < -(lorentzForm ((1, v) : Minkowski n) (1, 0)) := by
  obtain ⟨_, h2, _⟩ := negativeKillingEnergy n hdim ((1, 0) : Minkowski n)
  have hξ : IsFutureTimelike ((1, 0) : Minkowski n) := by
    rw [isFutureTimelike_iff]
    simp
  have hp0 : ((1, v) : Minkowski n) ≠ 0 := by
    intro h
    have h1 := congrArg Prod.fst h
    simp at h1
  have hfc : lorentzForm ((1, v) : Minkowski n) (1, v) ≤ 0 ∧ (0 : ℝ) ≤ ((1, v) : Minkowski n).1 := by
    constructor
    · rw [lorentzForm_self, hv]
      norm_num
    · simp
  exact h2 hξ _ hp0 hfc

-- A future null vector gives nonnegative energy on every future causal `p`.
-- Here `ξ = (1, v)` is null and `p = (1, 0)` is timelike.
example (n : ℕ) (hdim : 1 ≤ n) (v : EuclideanSpace ℝ (Fin n)) (hv : ‖v‖ = 1) :
    (0 : ℝ) ≤ -(lorentzForm ((1, 0) : Minkowski n) (1, v)) := by
  obtain ⟨_, _, h3⟩ := negativeKillingEnergy n hdim ((1, v) : Minkowski n)
  have hξ0 : ((1, v) : Minkowski n) ≠ 0 := by
    intro h
    have h1 := congrArg Prod.fst h
    simp at h1
  have hξl : IsLightlike ((1, v) : Minkowski n) := by
    rw [IsLightlike, lorentzForm_self, hv]
    norm_num
  have hξ1 : (0 : ℝ) < ((1, v) : Minkowski n).1 := by simp
  have hfc : lorentzForm ((1, 0) : Minkowski n) (1, 0) ≤ 0 ∧ (0 : ℝ) ≤ ((1, 0) : Minkowski n).1 := by
    constructor
    · simp [lorentzForm_apply]
    · simp
  exact (h3 hξ0 hξl hξ1 _ hfc).1

-- Equality holds on the positive ray: `E (2 • ξ) = 0` for future null `ξ`.
example (n : ℕ) (hdim : 1 ≤ n) (v : EuclideanSpace ℝ (Fin n)) (hv : ‖v‖ = 1) :
    -(lorentzForm ((2 : ℝ) • ((1, v) : Minkowski n)) (1, v)) = 0 := by
  obtain ⟨_, _, h3⟩ := negativeKillingEnergy n hdim ((1, v) : Minkowski n)
  have hξ0 : ((1, v) : Minkowski n) ≠ 0 := by
    intro h
    have h1 := congrArg Prod.fst h
    simp at h1
  have hξl : IsLightlike ((1, v) : Minkowski n) := by
    rw [IsLightlike, lorentzForm_self, hv]
    norm_num
  have hξ1 : (0 : ℝ) < ((1, v) : Minkowski n).1 := by simp
  have hfc : lorentzForm ((2 : ℝ) • ((1, v) : Minkowski n)) ((2 : ℝ) • ((1, v) : Minkowski n)) ≤ 0 ∧
      (0 : ℝ) ≤ (((2 : ℝ) • ((1, v) : Minkowski n)) : Minkowski n).1 := by
    constructor
    · simp [lorentzForm_self, norm_smul, hv]
    · simp
  have hp0 : ((2 : ℝ) • ((1, v) : Minkowski n)) ≠ 0 := by
    intro h
    have h1 := congrArg Prod.fst h
    simp at h1
  obtain ⟨_, hEq⟩ := h3 hξ0 hξl hξ1 _ hfc
  have hiff := hEq hp0
  have hmem : ∃ a : ℝ, 0 < a ∧ (2 : ℝ) • ((1, v) : Minkowski n) = a • ((1, v) : Minkowski n) :=
    ⟨2, two_pos, rfl⟩
  exact hiff.mpr hmem

-- Zero energy on a nonzero future causal `p` forces `p` onto the positive ray.
-- Here `ξ = (1, v)` is null and `p = (3, 3 • v)` has `E p = 0`, so `p = a • ξ` for some `a > 0`.
example (n : ℕ) (hdim : 1 ≤ n) (v : EuclideanSpace ℝ (Fin n)) (hv : ‖v‖ = 1) :
    ∃ a : ℝ, 0 < a ∧ ((3, (3 : ℝ) • v) : Minkowski n) = a • ((1, v) : Minkowski n) := by
  obtain ⟨_, _, h3⟩ := negativeKillingEnergy n hdim ((1, v) : Minkowski n)
  have hξ0 : ((1, v) : Minkowski n) ≠ 0 := by
    intro h
    have h1 := congrArg Prod.fst h
    simp at h1
  have hξl : IsLightlike ((1, v) : Minkowski n) := by
    rw [IsLightlike, lorentzForm_self, hv]
    norm_num
  have hξ1 : (0 : ℝ) < ((1, v) : Minkowski n).1 := by simp
  have hnorm : ‖((3 : ℝ) • v : EuclideanSpace ℝ (Fin n))‖ = 3 := by
    rw [norm_smul, hv, Real.norm_eq_abs]
    norm_num
  have hfc : lorentzForm ((3, (3 : ℝ) • v) : Minkowski n) (3, (3 : ℝ) • v) ≤ 0 ∧
      (0 : ℝ) ≤ (((3, (3 : ℝ) • v)) : Minkowski n).1 := by
    constructor
    · rw [lorentzForm_self, hnorm]
      norm_num
    · simp
  have hp0 : ((3, (3 : ℝ) • v) : Minkowski n) ≠ 0 := by
    intro h
    have h1 := congrArg Prod.fst h
    simp at h1
  have hE0 : -(lorentzForm ((3, (3 : ℝ) • v) : Minkowski n) ((1, v) : Minkowski n)) = 0 := by
    have hinner : inner ℝ (((3 : ℝ) • v) : EuclideanSpace ℝ (Fin n)) v = 3 := by
      rw [inner_smul_left, real_inner_self_eq_norm_sq, hv]
      simp
    rw [lorentzForm_apply, hinner]
    norm_num
  obtain ⟨_, hEq⟩ := h3 hξ0 hξl hξ1 _ hfc
  exact (hEq hp0).mp hE0

-- Off the ray the energy is strict: `E (1, 0) ≠ 0` so `(1, 0)` is no positive multiple of `(1, v)`.
example (n : ℕ) (hdim : 1 ≤ n) (v : EuclideanSpace ℝ (Fin n)) (hv : ‖v‖ = 1) :
    ¬∃ a : ℝ, 0 < a ∧ ((1, 0) : Minkowski n) = a • ((1, v) : Minkowski n) := by
  obtain ⟨_, _, h3⟩ := negativeKillingEnergy n hdim ((1, v) : Minkowski n)
  have hξ0 : ((1, v) : Minkowski n) ≠ 0 := by
    intro h
    have h1 := congrArg Prod.fst h
    simp at h1
  have hξl : IsLightlike ((1, v) : Minkowski n) := by
    rw [IsLightlike, lorentzForm_self, hv]
    norm_num
  have hξ1 : (0 : ℝ) < ((1, v) : Minkowski n).1 := by simp
  have hfc : lorentzForm ((1, 0) : Minkowski n) (1, 0) ≤ 0 ∧ (0 : ℝ) ≤ ((1, 0) : Minkowski n).1 := by
    constructor
    · simp [lorentzForm_apply]
    · simp
  have hp0 : ((1, 0) : Minkowski n) ≠ 0 := by
    intro h
    have h1 := congrArg Prod.fst h
    simp at h1
  obtain ⟨_, hEq⟩ := h3 hξ0 hξl hξ1 _ hfc
  have hiff := hEq hp0
  have hne : -(lorentzForm ((1, 0) : Minkowski n) ((1, v) : Minkowski n)) ≠ 0 := by
    simp [lorentzForm_apply]
  intro hmem
  exact hne (hiff.mpr hmem)

end MathlibExtTest.Physics.NegativeKillingEnergy
