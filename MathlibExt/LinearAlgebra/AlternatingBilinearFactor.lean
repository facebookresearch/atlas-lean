/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Algebra.Basic
public import Mathlib.Algebra.Field.Basic
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring

/-!
# Alternating bilinear forms vanishing on a hyperplane

If an alternating bilinear form `B` on a vector space vanishes on `ker φ × ker φ` for a linear functional
`φ`, then `B = φ ∧ ψ` for some functional `ψ`, i.e. `B x y = φ x ψ y - ψ x φ y`.

## Main declarations

* `LinearMap.exists_eq_wedge_of_alternating_of_ker`
-/

@[expose] public section

namespace LinearMap

/-- Over a field `K`, an alternating bilinear form vanishing on `ker φ × ker φ` has the form
`B x y = φ x * ψ y - ψ x * φ y` for some functional `ψ`. -/
theorem exists_eq_wedge_of_alternating_of_ker
    {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (φ : V →ₗ[K] K) (B : V →ₗ[K] V →ₗ[K] K)
    (halt : ∀ x : V, B x x = 0)
    (hker : ∀ x y : V, φ x = 0 → φ y = 0 → B x y = 0) :
    ∃ ψ : V →ₗ[K] K, ∀ x y : V,
      B x y = φ x * ψ y - ψ x * φ y := by
  by_cases hφ : φ = 0
  · subst φ
    refine ⟨0, ?_⟩
    intro x y
    have h := hker x y (by simp) (by simp)
    simpa using h
  obtain ⟨v, hv⟩ : ∃ v : V, φ v ≠ 0 := by
    by_contra hn
    apply hφ
    ext x
    simp only [LinearMap.zero_apply]
    by_contra hx
    exact hn ⟨x, hx⟩
  let v₀ : V := (φ v)⁻¹ • v
  have hv₀ : φ v₀ = 1 := by
    simp [v₀, hv]
  have hskew (x y : V) : B x y = -B y x := by
    have hxy := halt (x + y)
    have hx := halt x
    have hy := halt y
    simp only [map_add, LinearMap.add_apply] at hxy
    rw [hx, hy] at hxy
    linear_combination hxy
  refine ⟨B v₀, ?_⟩
  intro x y
  have hx0 : φ (x - φ x • v₀) = 0 := by
    simp [hv₀]
  have hy0 : φ (y - φ y • v₀) = 0 := by
    simp [hv₀]
  have hk := hker (x - φ x • v₀) (y - φ y • v₀) hx0 hy0
  simp only [map_sub, map_smul, LinearMap.sub_apply,
    LinearMap.smul_apply, smul_eq_mul] at hk
  rw [hskew x v₀, halt v₀] at hk
  linear_combination hk

end LinearMap
