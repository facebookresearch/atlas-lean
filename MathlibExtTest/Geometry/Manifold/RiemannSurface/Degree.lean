/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
public import MathlibExt.Geometry.Manifold.RiemannSurface.Degree

/-!
# Tests for the degree of a holomorphic map between compact Riemann surfaces
-/

@[expose] public section

open Set Filter Topology
open scoped Manifold ContDiff

namespace MathlibExtTest.Geometry.Manifold.RiemannSurface.Degree

open _root_.RiemannSurface

variable {X : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ConnectedSpace X]
  [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]
  {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] [ConnectedSpace Y] [Nonempty Y]
  [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]

-- `degree` needs only the charted-space structures of the two spaces and the holomorphy of the
-- map: this fails if `degree` takes any further binder.
universe u in
noncomputable example : ∀ {X : Type u} [TopologicalSpace X] [ChartedSpace ℂ X] {Y : Type u}
    [TopologicalSpace Y] [ChartedSpace ℂ Y] (f : X → Y),
    ContMDiff (modelWithCornersSelf ℂ ℂ) (modelWithCornersSelf ℂ ℂ) ω f → ℕ :=
  @degree

-- The multiplicity of a map constant near a point is `0` there, without holomorphy.
example {X Y : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [TopologicalSpace Y]
    [ChartedSpace ℂ Y] (y₀ : Y) (p : X) : multiplicityAt (fun _ : X ↦ y₀) p = 0 :=
  multiplicityAt_eq_zero (Eventually.of_forall fun _ ↦ rfl)

-- A constant map has degree `0`.
example (y₀ : Y) : degree (fun _ : X ↦ y₀) contMDiff_const = 0 :=
  (degree_eq_zero_iff contMDiff_const).mpr fun _ _ ↦ rfl

-- The fibre degree of a holomorphic map is the same over all points, and equals the degree.
example (f : X → Y) (hf : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω f) (y y' : Y) :
    fiberDegree f y = fiberDegree f y' := by
  rw [← degree_eq_fiberDegree hf, ← degree_eq_fiberDegree hf]

-- A nonconstant map has positive degree and is surjective.
example (f : X → Y) (hf : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω f) {a b : X} (hab : f a ≠ f b) :
    0 < degree f hf ∧ Function.Surjective f := by
  have h : degree f hf ≠ 0 := fun h ↦ hab ((degree_eq_zero_iff hf).mp h a b)
  exact ⟨Nat.pos_of_ne_zero h, surjective_of_degree_ne_zero hf h⟩

-- The identity of a compact Riemann surface has multiplicity `1` everywhere and singleton
-- fibres, so its degree is `1`.
example : degree (id : Y → Y) contMDiff_id = 1 := by
  obtain ⟨x⟩ := ‹Nonempty Y›
  rw [degree_eq_fiberDegree contMDiff_id x, fiberDegree]
  have hfib : (id : Y → Y) ⁻¹' {x} = {x} := by ext; simp
  rw [hfib, finsum_mem_singleton]
  refine (multiplicityAt_eq_one_iff (Eventually.of_forall fun _ ↦ mdifferentiableAt_id)).mpr ?_
  rw [mfderiv_id]
  intro h
  exact one_ne_zero (α := ℂ) (congrArg (fun L ↦ L (1 : ℂ)) h)

-- Each fibre of a nonconstant holomorphic map on a compact surface is finite.
example (f : X → Y) (hf : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω f) {a b : X} (hab : f a ≠ f b) (y : Y) :
    (f ⁻¹' {y}).Finite :=
  finite_preimage_singleton (hf.mdifferentiable (by simp))
    (not_eventually_eq_of_ne (hf.mdifferentiable (by simp)) hab) y

end MathlibExtTest.Geometry.Manifold.RiemannSurface.Degree
