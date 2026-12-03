/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Convex.ConicDuality
import Mathlib.Analysis.InnerProductSpace.PiL2

open Set
open scoped InnerProductSpace
open MathlibExt.Analysis.Convex.ConicDuality

private abbrev Plane := EuclideanSpace ℝ (Fin 2)

private noncomputable def quadrant : ProperCone ℝ Plane :=
  (ProperCone.positive ℝ ℝ).comap (EuclideanSpace.proj 0) ⊓
    (ProperCone.positive ℝ ℝ).comap (EuclideanSpace.proj 1)

private theorem mem_quadrant (x : Plane) : x ∈ quadrant ↔ 0 ≤ x 0 ∧ 0 ≤ x 1 := Iff.rfl

-- Minimize x₀ + 2x₁ on the nonnegative quadrant with x₀ + x₁ = 2.
-- (1, 1) is strictly feasible and the primal optimum is 2, at (2, 0).
example :
    let A : Plane →ₗ[ℝ] ℝ := EuclideanSpace.projₗ 0 + EuclideanSpace.projₗ 1
    let c : Plane := EuclideanSpace.single 0 1 + EuclideanSpace.single 1 2
    IsGreatest ((fun y : ℝ ↦ ⟪(2 : ℝ), y⟫_ℝ) ''
      {y | c - A.adjoint y ∈ ProperCone.innerDual (quadrant : Set Plane)}) 2 := by
  dsimp only
  let A : Plane →ₗ[ℝ] ℝ := EuclideanSpace.projₗ 0 + EuclideanSpace.projₗ 1
  let c : Plane := EuclideanSpace.single 0 1 + EuclideanSpace.single 1 2
  have hA (x : Plane) : A x = x 0 + x 1 := rfl
  have hc (x : Plane) : ⟪c, x⟫_ℝ = x 0 + 2 * x 1 := by
    simp [c, inner_add_left, EuclideanSpace.inner_single_left]
  apply (conic_weak_and_strong_duality quadrant A 2 c).2
  · have hmem : (2 : ℝ) ∈ (fun x : Plane ↦ ⟪c, x⟫_ℝ) '' {x | x ∈ quadrant ∧ A x = 2} := by
      refine ⟨EuclideanSpace.single 0 2, ⟨?_, ?_⟩, ?_⟩
      · simp [mem_quadrant]
      · simp [hA]
      · simp [hc]
    refine ⟨?_, fun _ h ↦ h hmem⟩
    rintro _ ⟨x, ⟨hx, hb⟩, rfl⟩
    change 2 ≤ ⟪c, x⟫_ℝ
    rw [hA] at hb
    rw [hc]
    linarith [(mem_quadrant x).mp hx |>.2]
  · let x : Plane := EuclideanSpace.single 0 1 + EuclideanSpace.single 1 1
    refine ⟨x, ?_, ?_⟩
    · let U : Set Plane := {z | 0 < z 0 ∧ 0 < z 1}
      have hopen : IsOpen U := (isOpen_Ioi.preimage (EuclideanSpace.proj 0).continuous).inter
        (isOpen_Ioi.preimage (EuclideanSpace.proj 1).continuous)
      have hsub : U ⊆ (quadrant : Set Plane) :=
        fun z hz ↦ (mem_quadrant z).mpr ⟨hz.1.le, hz.2.le⟩
      apply interior_maximal hsub hopen
      change 0 < x 0 ∧ 0 < x 1
      simp [x]
    · norm_num [hA, x]

-- The two scalar equations are both x = 2, so the equality map has proper range.
-- The cone is the entire line and is not salient. The primal and dual values are 6.
example :
    let d : Plane := EuclideanSpace.single 0 1 + EuclideanSpace.single 1 1
    let A : ℝ →ₗ[ℝ] Plane := (LinearMap.id : ℝ →ₗ[ℝ] ℝ).smulRight d
    let b := A 2
    IsGreatest ((fun y : Plane ↦ ⟪b, y⟫_ℝ) ''
      {y | (3 : ℝ) - A.adjoint y ∈ ProperCone.innerDual (⊤ : ProperCone ℝ ℝ)}) 6 := by
  dsimp only
  let d : Plane := EuclideanSpace.single 0 1 + EuclideanSpace.single 1 1
  let A : ℝ →ₗ[ℝ] Plane := (LinearMap.id : ℝ →ₗ[ℝ] ℝ).smulRight d
  have hA (x : ℝ) : A x 0 = x := by simp [A, d]
  apply (conic_weak_and_strong_duality ⊤ A (A 2) 3).2
  · have hmem : (6 : ℝ) ∈ (fun x : ℝ ↦ ⟪(3 : ℝ), x⟫_ℝ) ''
        {x | x ∈ (⊤ : ProperCone ℝ ℝ) ∧ A x = A 2} := by
      exact ⟨2, ⟨by simp, rfl⟩, by norm_num [Real.inner_apply]⟩
    refine ⟨?_, fun _ h ↦ h hmem⟩
    rintro _ ⟨x, ⟨_, hx⟩, rfl⟩
    have := congrArg (fun z : Plane ↦ z 0) hx
    change A x 0 = A 2 0 at this
    rw [hA, hA] at this
    norm_num [this, Real.inner_apply]
  · exact ⟨2, by simp, rfl⟩

-- The identity constraint forces x = 0 on the boundary of the nonnegative ray.
-- Weak duality still applies; no strictly feasible point is needed.
example : ⟪(0 : ℝ), -1⟫_ℝ ≤ ⟪(1 : ℝ), 0⟫_ℝ := by
  let K := ProperCone.positive ℝ ℝ
  let A : ℝ →ₗ[ℝ] ℝ := LinearMap.id
  have hx : (0 : ℝ) ∈ {x | x ∈ K ∧ A x = 0} := ⟨K.zero_mem, rfl⟩
  have hy : (1 : ℝ) - A.adjoint (-1) ∈ ProperCone.innerDual (K : Set ℝ) := by
    apply ProperCone.mem_innerDual.mpr
    intro x hx
    have hx' : 0 ≤ x := hx
    simpa [A, Real.inner_apply] using mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hx'
  exact (conic_weak_and_strong_duality K A 0 1).1 0 hx (-1) hy
