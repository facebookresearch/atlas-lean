/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.LinearAlgebra.PrescribedOuterInverse
import Mathlib.LinearAlgebra.Prod
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open LinearMap Submodule Function PrescribedOuterInverse

-- Jiří Lebl, Basic Analysis II, v6.3, §8.1, Exercise 8.1.12(a,b), p. 19, https://www.jirka.org/ra/.
-- The two underlying sets are real vector subspaces, with the inherited operations.
example {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    (A : V →ₗ[ℝ] W) : (∃ N : Submodule ℝ V, (N : Set V) = {x | A x = 0}) ∧
    (∃ S : Submodule ℝ W, (S : Set W) = {y | ∃ x, A x = y}) :=
  ⟨⟨ker A, rfl⟩, ⟨range A, by ext; simp⟩⟩

private abbrev Plane := ℤ × ℤ

private def oblique : Plane →ₗ[ℤ] Plane :=
  (LinearMap.inl ℤ ℤ ℤ) ∘ₗ (LinearMap.fst ℤ ℤ ℤ + LinearMap.snd ℤ ℤ ℤ)

private abbrev planeId : Plane →ₗ[ℤ] Plane := LinearMap.id

private theorem oblique_fixed (y : Plane) : oblique (planeId (oblique y)) = oblique y := by
  ext <;> simp [oblique]

-- For P(a,b)=(a+b,0), P(2,3)=(5,0). The residual (−3,3) belongs to the slanted kernel,
-- not the vertical axis. Conversely the range and residual tests recover this value for any
-- other outer inverse of the identity with those submodules.
example (G : Plane →ₗ[ℤ] Plane) (hg : ∀ y, G (planeId (G y)) = G y)
    (hr : range G = range oblique) (hk : ker G = ker oblique) :
    ((5, 0) : Plane) ∈ range oblique ∧ ((-3, 3) : Plane) ∈ ker oblique ∧ G (2, 3) = (5, 0) := by
  have hp : oblique (2, 3) = (5, 0) := by decide
  have hh := (value_iff oblique_fixed (2, 3) (5, 0)).mp hp
  have hv := (value_iff hg (2, 3) (5, 0)).mpr (by simpa only [hr, hk] using hh)
  exact ⟨hh.1, hh.2, hv⟩

-- Knowing the formula on integer pairs recovers both submodules; conversely the same range and
-- kernel recover every computed value, not just the sample above.
example (G : Plane →ₗ[ℤ] Plane) (hg : ∀ y, G (planeId (G y)) = G y) :
    (∀ a b, G (a, b) = (a + b, 0)) ↔ range G = range oblique ∧ ker G = ker oblique := by
  constructor
  · intro he; apply (equal_iff hg oblique_fixed).mp
    exact LinearMap.ext fun x => he x.1 x.2
  · intro h a b; exact LinearMap.congr_fun ((equal_iff hg oblique_fixed).mpr h) (a, b)

-- Identical range alone does not determine an outer inverse: the projection along the vertical
-- axis and the oblique projection have different kernels.
example : let Q := (LinearMap.inl ℤ ℤ ℤ) ∘ₗ LinearMap.fst ℤ ℤ ℤ
    range oblique = range Q ∧ ker oblique ≠ ker Q := by
  intro Q
  have hq (y : Plane) : Q (planeId (Q y)) = Q y := rfl
  have hr : range oblique = range Q := by
    ext y; constructor
    · rintro ⟨x, rfl⟩; exact ⟨oblique x, rfl⟩
    · rintro ⟨x, rfl⟩; exact ⟨Q x, by ext <;> simp [Q, oblique]⟩
  refine ⟨hr, fun hk => ?_⟩
  have he := (equal_iff oblique_fixed hq).mpr ⟨hr, hk⟩
  have h := LinearMap.congr_fun he (0, 1); norm_num [Q, oblique, Prod.ext_iff] at h

-- On ℤ, doubling is injective but the class of 1 has no preimage even modulo the zero kernel.
-- Over ℚ the corresponding restricted quotient map is bijective.
example : ¬ ∃ G : ℤ →ₗ[ℤ] ℤ, (∀ y, G ((2 : ℤ) • G y) = G y) ∧ range G = ⊤ ∧ ker G = ⊥ := by
  let A := (2 : ℤ) • (LinearMap.id : ℤ →ₗ[ℤ] ℤ)
  intro h
  obtain ⟨x, hx⟩ := ((prescribed_iff A ⊤ ⊥).mp h).surjective ((⊥ : Submodule ℤ ℤ).mkQ 1)
  have he := (Submodule.Quotient.eq (⊥ : Submodule ℤ ℤ)).mp hx
  change (2 : ℤ) * (x : ℤ) - 1 = 0 at he; omega

example : ∃ G : ℚ →ₗ[ℚ] ℚ, (∀ y, G ((2 : ℚ) • G y) = G y) ∧ range G = ⊤ ∧ ker G = ⊥ := by
  let A := (2 : ℚ) • (LinearMap.id : ℚ →ₗ[ℚ] ℚ)
  apply (prescribed_iff A ⊤ ⊥).mpr
  constructor
  · intro x z hx; apply Subtype.ext
    have he := (Submodule.Quotient.eq (⊥ : Submodule ℚ ℚ)).mp hx
    change (2 : ℚ) * (x : ℚ) - 2 * (z : ℚ) = 0 at he; linarith
  · intro q; obtain ⟨y, rfl⟩ := (⊥ : Submodule ℚ ℚ).mkQ_surjective q
    refine ⟨⟨y/2, Submodule.mem_top⟩, ?_⟩; apply (Submodule.Quotient.eq _).mpr
    change 2 * (y/2) - y = 0; ring

-- An outer inverse of the identity need not be its inner inverse: P misses (0,1).
example : range oblique ⊔ ker (LinearMap.id : Plane →ₗ[ℤ] Plane) ≠ ⊤ := by
  intro he; have h := (inner_iff oblique_fixed).mpr he (0, 1)
  norm_num [oblique, Prod.ext_iff] at h

-- For A=P instead, P is reflexive: its range and kernel sum to the entire integer plane.
example : range oblique ⊔ ker oblique = ⊤ := by
  have h (y : Plane) : oblique (oblique (oblique y)) = oblique y :=
    (oblique_fixed (oblique y)).trans (oblique_fixed y)
  exact (inner_iff h).mp h

-- Adding a perturbation into ker P preserves this outer inverse; adding the identity does not.
example (H : Plane →ₗ[ℤ] Plane) (hH : ∀ x, (H x).1 + (H x).2 = 0) :
    (∀ y, oblique ((planeId + H) (oblique y)) = oblique y) ∧
    ¬ (∀ y, oblique ((planeId + planeId) (oblique y)) = oblique y) := by
  constructor
  · apply (perturbation_iff oblique_fixed H).mpr
    rintro _ ⟨x, _, rfl⟩; exact Prod.ext (hH x) rfl
  · intro h
    have hle := (perturbation_iff oblique_fixed LinearMap.id).mp h
    have hx : (oblique (1, 0)) ∈ ker oblique := hle ⟨_, mem_range_self _ (1, 0), rfl⟩
    norm_num [mem_ker, oblique, Prod.ext_iff] at hx
