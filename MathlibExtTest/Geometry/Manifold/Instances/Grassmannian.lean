/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.Manifold.Instances.Grassmannian

@[expose] public section

open scoped Manifold ContDiff
open Module

namespace MathlibExtTest.Geometry.Manifold.Instances.Grassmannian

open RealGrassmannian

/-! The Grassmannian of planes in `ℝ⁴`, a `4`-dimensional manifold. -/

example : T2Space (RealGrassmannian 2 4) := inferInstance

example : SecondCountableTopology (RealGrassmannian 2 4) := inferInstance

noncomputable example : ChartedSpace (Model 2 4) (RealGrassmannian 2 4) := inferInstance

example : IsManifold 𝓘(ℝ, Model 2 4) ∞ (RealGrassmannian 2 4) := inferInstance

example : IsManifold 𝓘(ℝ, Model 2 4) ω (RealGrassmannian 2 4) := inferInstance

/-- The model space, and so the Grassmannian of planes in `ℝ⁴`, has dimension `4`. -/
example : finrank ℝ (Model 2 4) = 4 := finrank_model

/-! A chart value on the Grassmannian of lines in the plane. -/

/-- The coordinate isomorphism `ℝ² ≃ ℝ × ℝ`, `v ↦ (v 0, v 1)`. -/
private noncomputable def g₀ : (Fin 2 → ℝ) ≃ₗ[ℝ] (Fin 1 → ℝ) × (Fin (2 - 1) → ℝ) :=
  (LinearEquiv.funCongrLeft ℝ ℝ finSumFinEquiv).trans
    (LinearEquiv.sumArrowLequivProdArrow (Fin 1) (Fin 1) ℝ ℝ)

private theorem g₀_apply (v : Fin 2 → ℝ) : (g₀ v).1 0 = v 0 ∧ (g₀ v).2 0 = v 1 :=
  ⟨rfl, rfl⟩

/-- The line spanned by `(1, 2)`. -/
private noncomputable def line : RealGrassmannian 1 2 :=
  ⟨ℝ ∙ ![1, 2], finrank_span_singleton (by simp)⟩

/-- The chart of `g₀` sends the line spanned by `(1, 2)` to the linear map `x ↦ 2 x`, whose graph
it is. -/
example : graphCoord g₀ line = (2 : ℝ) • ContinuousLinearMap.id ℝ (Fin 1 → ℝ) := by
  have hmem : line ∈ chartSource g₀ := by
    intro v hv h1
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hv
    have : c = 0 := by simpa [(g₀_apply _).1] using congrFun h1 0
    simp [this]
  rw [graphCoord_eq_iff hmem]
  intro v hv
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hv
  ext i
  fin_cases i
  change (g₀ (c • ![1, 2])).2 0 = (2 : ℝ) * (g₀ (c • ![1, 2])).1 0
  rw [(g₀_apply _).2, (g₀_apply _).1]
  simp
  ring

/-- Inverse charts: the line `g₀⁻¹ (graph A)` lies in the source of the chart of `g₀` and is sent
back to `A`. -/
example (A : (Fin 1 → ℝ) →L[ℝ] (Fin (2 - 1) → ℝ)) :
    graphSubmodule g₀ A ∈ chartSource g₀ ∧ graphCoord g₀ (graphSubmodule g₀ A) = A :=
  ⟨graphSubmodule_mem_chartSource A, graphCoord_graphSubmodule A⟩

/-! The transition from a chart to itself is the identity: its denominator is `1` and its
numerator is `A`. -/

example (g : (Fin 4 → ℝ) ≃ₗ[ℝ] (Fin 2 → ℝ) × (Fin (4 - 2) → ℝ)) (A : Model 2 4) :
    transitionDenom g g A = 1 ∧ transitionNumer g g A = A := by
  constructor <;> ext x <;> simp [transitionDenom, transitionNumer]

/-! Edge cases: `k = 0` and `k = n`, where the Grassmannian is a single point (it is nonempty and
has at most one element) and the model space is zero-dimensional, and `k > n`, where it is
empty. -/

example : IsManifold 𝓘(ℝ, Model 0 3) ∞ (RealGrassmannian 0 3) := inferInstance

example : IsManifold 𝓘(ℝ, Model 3 3) ∞ (RealGrassmannian 3 3) := inferInstance

example : finrank ℝ (Model 3 3) = 0 := finrank_model

example : Subsingleton (RealGrassmannian 0 3) ∧ Nonempty (RealGrassmannian 0 3) :=
  ⟨⟨fun V W ↦ RealGrassmannian.ext <| by
    rw [Submodule.finrank_eq_zero.mp V.finrank_coe, Submodule.finrank_eq_zero.mp W.finrank_coe]⟩,
    ⟨⟨⊥, by simp⟩⟩⟩

example : Subsingleton (RealGrassmannian 3 3) ∧ Nonempty (RealGrassmannian 3 3) := by
  refine ⟨⟨fun V W ↦ RealGrassmannian.ext ?_⟩, ⟨⟨⊤, by simp⟩⟩⟩
  have h : ∀ U : RealGrassmannian 3 3, (U : Submodule ℝ (Fin 3 → ℝ)) = ⊤ := fun U ↦
    Submodule.eq_top_of_finrank_eq (by rw [U.finrank_coe, finrank_fin_fun])
  rw [h V, h W]

example : IsEmpty (RealGrassmannian 4 3) := isEmpty_of_lt (by norm_num)

/-! Common complements. -/

example (V T : Submodule ℝ (Fin 5 → ℝ)) (h : finrank ℝ V = finrank ℝ T) :
    ∃ W : Submodule ℝ (Fin 5 → ℝ), IsCompl V W ∧ IsCompl T W :=
  Submodule.exists_isCompl_isCompl_of_finrank_eq V T h

/-- The line spanned by `(1, 2)` in `ℝ²` has a complement spanned by a standard basis vector. -/
example : ∃ J : Finset (Fin 2), IsCompl (ℝ ∙ (![1, 2] : Fin 2 → ℝ))
    (Submodule.span ℝ ((fun j ↦ Pi.single j (1 : ℝ)) '' (J : Set (Fin 2)))) :=
  Submodule.exists_isCompl_span_single _

end MathlibExtTest.Geometry.Manifold.Instances.Grassmannian
