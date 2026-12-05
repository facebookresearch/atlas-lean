/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
public import MathlibExt.Geometry.Manifold.RiemannSurface.Multiplicity

/-!
# Tests for multiplicity and ramification of holomorphic maps
-/

@[expose] public section

open Set Filter Topology
open scoped Manifold ContDiff

namespace MathlibExtTest.Geometry.Manifold.RiemannSurface.Multiplicity

open _root_.RiemannSurface

-- Analytic and smooth complex manifolds carry the `C¹` instance used throughout.
example {Z : Type*} [TopologicalSpace Z] [ChartedSpace ℂ Z] [IsManifold 𝓘(ℂ) ω Z] :
    IsManifold 𝓘(ℂ) 1 Z := inferInstance

example {Z : Type*} [TopologicalSpace Z] [ChartedSpace ℂ Z] [IsManifold 𝓘(ℂ) ∞ Z] :
    IsManifold 𝓘(ℂ) 1 Z := inferInstance

-- So the results apply directly to analytic manifolds, for instance finiteness of ramification.
example {Z : Type*} [TopologicalSpace Z] [ChartedSpace ℂ Z] [IsManifold 𝓘(ℂ) ω Z] [CompactSpace Z]
    (f : Z → Z) (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f) :
    {p | IsRamificationPoint f p}.Finite :=
  finite_setOf_isRamificationPoint hf

private theorem mdifferentiable_sq : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (fun z : ℂ ↦ z ^ 2) :=
  (by fun_prop : Differentiable ℂ fun z : ℂ ↦ z ^ 2).mdifferentiable

-- `z ↦ z ^ 2` has multiplicity `2` at `0`.
private theorem multiplicityAt_sq : multiplicityAt (fun z : ℂ ↦ z ^ 2) 0 = 2 := by
  have h : analyticOrderAt (fun z : ℂ ↦ z ^ 2) 0 = (2 : ℕ) := by
    have ha : AnalyticAt ℂ (fun z : ℂ ↦ z ^ 2) 0 := by fun_prop
    rw [ha.analyticOrderAt_eq_natCast]
    exact ⟨fun _ ↦ 1, analyticAt_const, one_ne_zero, Eventually.of_forall fun z ↦ by simp⟩
  simp only [multiplicityAt, writtenInExtChartAt_model_space, extChartAt_model_space_eq_id]
  simp [analyticOrderNatAt, h]

example : IsRamificationPoint (fun z : ℂ ↦ z ^ 2) 0 := by
  simp [IsRamificationPoint, multiplicityAt_sq]

-- So `z ↦ z ^ 2` is not constant near `0`, and its derivative vanishes at `0`.
example : ¬ ∀ᶠ z in 𝓝 (0 : ℂ), z ^ 2 = (0 : ℂ) ^ 2 :=
  (one_le_multiplicityAt_iff (Eventually.of_forall mdifferentiable_sq)).mp
    (by rw [multiplicityAt_sq]; norm_num)

example : mfderiv 𝓘(ℂ) 𝓘(ℂ) (fun z : ℂ ↦ z ^ 2) 0 = 0 := by
  have hf := Eventually.of_forall (f := 𝓝 (0 : ℂ)) mdifferentiable_sq
  refine (isRamificationPoint_iff hf ((one_le_multiplicityAt_iff hf).mp ?_)).mp ?_
  · rw [multiplicityAt_sq]; norm_num
  · simp [IsRamificationPoint, multiplicityAt_sq]

-- The identity of an analytic manifold has multiplicity `1` everywhere.
example {Z : Type*} [TopologicalSpace Z] [ChartedSpace ℂ Z] [IsManifold 𝓘(ℂ) ω Z] (p : Z) :
    multiplicityAt (id : Z → Z) p = 1 := by
  refine (multiplicityAt_eq_one_iff (Eventually.of_forall fun _ ↦ mdifferentiableAt_id)).mpr ?_
  rw [mfderiv_id]
  intro h
  have := congrArg (fun L ↦ L (1 : ℂ)) h
  exact one_ne_zero (α := ℂ) this

-- The multiplicity computed in a chart other than the preferred one: the translation chart
-- `z ↦ z + 1` on `ℂ`, in which `z ↦ z ^ 2` reads `z ↦ (z - 1) ^ 2 + 1`; the order at `1` is `2`.
private theorem addRight_mem_maximalAtlas :
    (Homeomorph.addRight (1 : ℂ)).toOpenPartialHomeomorph ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 ℂ :=
  OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn _
    (by simpa using (ContDiff.contMDiff (n := 1) (f := fun z : ℂ ↦ z + 1)
      (contDiff_id.add contDiff_const)).contMDiffOn (s := univ))
    (by simpa [Homeomorph.addRight_symm] using (ContDiff.contMDiff (n := 1)
      (f := fun z : ℂ ↦ z + -1) (contDiff_id.add contDiff_const)).contMDiffOn (s := univ))

example : multiplicityAt (fun z : ℂ ↦ z ^ 2) 0 = 2 := by
  set e := (Homeomorph.addRight (1 : ℂ)).toOpenPartialHomeomorph
  rw [multiplicityAt_eq_analyticOrderNatAt addRight_mem_maximalAtlas addRight_mem_maximalAtlas
    (e := e) (e' := e) (by simp [e]) (by simp [e]) (Eventually.of_forall mdifferentiable_sq),
    analyticOrderNatAt]
  have ha : AnalyticAt ℂ (fun z ↦ (e ∘ (fun z : ℂ ↦ z ^ 2) ∘ e.symm) z -
      (e ∘ (fun z : ℂ ↦ z ^ 2) ∘ e.symm) (e 0)) (e 0) := by
    simp only [e, Homeomorph.toOpenPartialHomeomorph_apply,
      Homeomorph.toOpenPartialHomeomorph_symm_apply, Homeomorph.coe_addRight,
      Homeomorph.addRight_symm, Function.comp_apply]
    fun_prop
  rw [(ha.analyticOrderAt_eq_natCast (n := 2)).mpr ⟨fun _ ↦ 1, analyticAt_const, one_ne_zero,
    Eventually.of_forall fun z ↦ by simp [e, Homeomorph.addRight_symm]; ring⟩]
  rfl

-- A constant map: in any chart the order of vanishing of `z ↦ G z - G (e p)` is `⊤`, and the
-- multiplicity, its `analyticOrderNatAt`, is `0`; computed here in the translation chart.
example (c : ℂ) :
    analyticOrderAt (fun z ↦ ((Homeomorph.addRight (1 : ℂ)).toOpenPartialHomeomorph ∘
        (fun _ : ℂ ↦ c) ∘ (Homeomorph.addRight (1 : ℂ)).toOpenPartialHomeomorph.symm) z -
      ((Homeomorph.addRight (1 : ℂ)).toOpenPartialHomeomorph ∘ (fun _ : ℂ ↦ c) ∘
        (Homeomorph.addRight (1 : ℂ)).toOpenPartialHomeomorph.symm)
          ((Homeomorph.addRight (1 : ℂ)).toOpenPartialHomeomorph 0))
      ((Homeomorph.addRight (1 : ℂ)).toOpenPartialHomeomorph 0) = ⊤ ∧
    multiplicityAt (fun _ : ℂ ↦ c) 0 = 0 := by
  set e := (Homeomorph.addRight (1 : ℂ)).toOpenPartialHomeomorph
  have htop : analyticOrderAt (fun z ↦ (e ∘ (fun _ : ℂ ↦ c) ∘ e.symm) z -
      (e ∘ (fun _ : ℂ ↦ c) ∘ e.symm) (e 0)) (e 0) = ⊤ := by
    simp only [Function.comp_apply, sub_self]
    exact analyticOrderAt_eq_top.mpr (Eventually.of_forall fun _ ↦ rfl)
  refine ⟨htop, ?_⟩
  rw [multiplicityAt_eq_analyticOrderNatAt addRight_mem_maximalAtlas addRight_mem_maximalAtlas
    (e := e) (e' := e) (by simp [e]) (by simp [e])
    (Eventually.of_forall fun _ ↦ mdifferentiableAt_const), analyticOrderNatAt, htop]
  rfl

-- The local normal form of `z ↦ z ^ 2` at `0`.
example : ∃ u : ℂ → ℂ, ∃ s : Set ℂ, IsOpen s ∧ chartAt ℂ (0 : ℂ) 0 ∈ s ∧
    u (chartAt ℂ (0 : ℂ) 0) = 0 ∧
    deriv u (chartAt ℂ (0 : ℂ) 0) ≠ 0 ∧ (∀ z ∈ s, AnalyticAt ℂ u z) ∧ InjOn u s ∧
      ∀ x ∈ (chartAt ℂ (0 : ℂ)).source, chartAt ℂ (0 : ℂ) x ∈ s →
        x ^ 2 ∈ (chartAt ℂ ((0 : ℂ) ^ 2)).source ∧
          chartAt ℂ ((0 : ℂ) ^ 2) (x ^ 2) =
            chartAt ℂ ((0 : ℂ) ^ 2) ((0 : ℂ) ^ 2) + u (chartAt ℂ (0 : ℂ) x) ^ 2 := by
  have hf := Eventually.of_forall (f := 𝓝 (0 : ℂ)) mdifferentiable_sq
  have hnc := (one_le_multiplicityAt_iff hf).mp (by rw [multiplicityAt_sq]; norm_num)
  simpa only [multiplicityAt_sq] using exists_eq_add_pow_multiplicityAt hf hnc

end MathlibExtTest.Geometry.Manifold.RiemannSurface.Multiplicity
