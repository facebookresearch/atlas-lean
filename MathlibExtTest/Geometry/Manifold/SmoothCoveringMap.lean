/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Geometry.Manifold.Instances.Sphere
import MathlibExt.Topology.Covering.Lemmas
public import MathlibExt.Geometry.Manifold.SmoothCoveringMap

@[expose] public section

open scoped Manifold ContDiff

namespace MathlibExtTest.Geometry.Manifold.SmoothCoveringMap

/-! ### The covering `ℝ → S¹` -/

-- The exponential covering `ℝ → S¹` gives `ℝ` a pulled-back smooth structure, modelled on the
-- circle's model, for which `ℝ` is a Hausdorff smooth manifold and the exponential is a smooth
-- local diffeomorphism.
example :
    letI := Circle.isCoveringMap_exp.isLocalHomeomorph.pullbackChartedSpace
      (H := EuclideanSpace ℝ (Fin 1))
    IsManifold (𝓡 1) ∞ ℝ ∧ T2Space ℝ ∧ IsLocalDiffeomorph (𝓡 1) (𝓡 1) ∞ Circle.exp :=
  Circle.isCoveringMap_exp.isManifold_t2Space_isLocalDiffeomorph

-- Its chart at `0` is the restriction of the exponential near `0` followed by the chart of the
-- circle at `1`.
example :
    @chartAt _ _ ℝ _ (Circle.isCoveringMap_exp.isLocalHomeomorph.pullbackChartedSpace
      (H := EuclideanSpace ℝ (Fin 1))) 0 =
      (Circle.isCoveringMap_exp.isLocalHomeomorph.localInverseAt 0).symm ≫ₕ
        chartAt (EuclideanSpace ℝ (Fin 1)) (Circle.exp 0) :=
  Circle.isCoveringMap_exp.isLocalHomeomorph.pullbackChartedSpace_chartAt 0

-- For this structure, every smooth map from a simply connected, locally path-connected charted
-- space (here `ℝ` itself, with its standard structure) to the circle lifts to a smooth map to the
-- covering space.
example {f : ℝ → Circle} (hf : ContMDiff 𝓘(ℝ) (𝓡 1) ∞ f) (x₀ : ℝ) (hx₀ : Circle.exp x₀ = f 0) :
    letI := Circle.isCoveringMap_exp.isLocalHomeomorph.pullbackChartedSpace
      (H := EuclideanSpace ℝ (Fin 1))
    ∃ f' : C(ℝ, ℝ), (f' 0 = x₀ ∧ Circle.exp ∘ f' = f ∧ ContMDiff 𝓘(ℝ) (𝓡 1) ∞ f') ∧
      ∀ g : C(ℝ, ℝ), g 0 = x₀ → Circle.exp ∘ g = f → g = f' := by
  let _ := Circle.isCoveringMap_exp.isLocalHomeomorph.pullbackChartedSpace
    (H := EuclideanSpace ℝ (Fin 1))
  exact Circle.isCoveringMap_exp.exists_lift_contMDiff
    Circle.isCoveringMap_exp.isManifold_t2Space_isLocalDiffeomorph.2.2 hf 0 x₀ hx₀

/-! ### General statements -/

section General

variable {E H M X P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [TopologicalSpace X]
  [ChartedSpace H X] [TopologicalSpace P] [ChartedSpace H P] {π : X → M}

-- Continuous lifts of smooth maps through local diffeomorphisms are smooth.
example (hπ : IsLocalDiffeomorph I I ∞ π) {f : P → X} (hf : Continuous f)
    (hπf : ContMDiff I I ∞ (π ∘ f)) : ContMDiff I I ∞ f :=
  (hπ.contMDiff_iff_comp hf).2 hπf

-- Continuous local sections of local diffeomorphisms are smooth.
example (hπ : IsLocalDiffeomorph I I ∞ π) {U : Set M} (hU : IsOpen U) {σ : M → X}
    (hσ : ContinuousOn σ U) (hπσ : ∀ y ∈ U, π (σ y) = y) : ContMDiffOn I I ∞ σ U :=
  hπ.contMDiffOn_of_section hU hσ hπσ

-- A homeomorphism over the base between two smooth coverings is a diffeomorphism.
example {X' : Type*} [TopologicalSpace X'] [ChartedSpace H X'] {π' : X' → M}
    (hπ : IsLocalDiffeomorph I I ∞ π) (hπ' : IsLocalDiffeomorph I I ∞ π') (h : X ≃ₜ X')
    (hh : π' ∘ h = π) : ⇑(hπ.diffeomorphOfHomeomorph hπ' h hh) = h := by
  simp

end General

-- Edge case: lifting through the identity of `ℝ`, which is a smooth covering map.
example {f : ℝ → ℝ} (hf : ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ f) :
    ∃ f' : C(ℝ, ℝ), (f' 0 = f 0 ∧ id ∘ f' = f ∧ ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ f') ∧
      ∀ g : C(ℝ, ℝ), g 0 = f 0 → id ∘ g = f → g = f' :=
  (Homeomorph.refl ℝ).isCoveringMap.exists_lift_contMDiff
    (Diffeomorph.refl 𝓘(ℝ) ℝ ∞).isLocalDiffeomorph hf 0 (f 0) rfl

-- Uniqueness of the pulled-back smooth structure.
example {E H M X X' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [TopologicalSpace X] {π : X → M} (hπ : IsLocalHomeomorph π) [TopologicalSpace X']
    [ChartedSpace H X'] (h : X' ≃ₜ X) (hπh : IsLocalDiffeomorph I I ∞ (π ∘ h)) :
    letI := hπ.pullbackChartedSpace (H := H)
    ∃ e : X' ≃ₘ^∞⟮I, I⟯ X, ⇑e = h :=
  hπ.exists_diffeomorph_pullbackChartedSpace h hπh

end MathlibExtTest.Geometry.Manifold.SmoothCoveringMap
