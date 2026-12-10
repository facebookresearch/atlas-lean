/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import MathlibExt.Analysis.ODE.SmoothDependence

/-!
# Tests for smooth dependence on initial data
-/

@[expose] public section

open Set
open scoped ContDiff

namespace MathlibExtTest.Analysis.ODE.SmoothDependence

-- A smooth field has smooth solutions.
example {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {U U₀ : Set E} {J : Set ℝ} {V : E → E} {θ : ℝ × E → E} {t₀ : ℝ} (hU : IsOpen U)
    (hU₀ : IsOpen U₀) (hJ : IsOpen J) (hJc : J.OrdConnected) (hV : ContDiffOn ℝ ∞ V U)
    (hmaps : MapsTo θ (J ×ˢ U₀) U) (hθ₀ : ∀ x ∈ U₀, θ (t₀, x) = x)
    (hθ : ∀ x ∈ U₀, IsIntegralCurveOn (fun t ↦ θ (t, x)) (fun _ ↦ V) J) (ht₀ : t₀ ∈ J) :
    ContDiffOn ℝ ∞ θ (J ×ˢ U₀) :=
  ODE.contDiffOn_solutions le_top hU hU₀ hJ hJc hV hmaps hθ₀ hθ ht₀

-- A `C²` field has `C²` solutions.
example {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {U U₀ : Set E} {J : Set ℝ} {V : E → E} {θ : ℝ × E → E} {t₀ : ℝ} (hU : IsOpen U)
    (hU₀ : IsOpen U₀) (hJ : IsOpen J) (hJc : J.OrdConnected) (hV : ContDiffOn ℝ 2 V U)
    (hmaps : MapsTo θ (J ×ˢ U₀) U) (hθ₀ : ∀ x ∈ U₀, θ (t₀, x) = x)
    (hθ : ∀ x ∈ U₀, IsIntegralCurveOn (fun t ↦ θ (t, x)) (fun _ ↦ V) J) (ht₀ : t₀ ∈ J) :
    ContDiffOn ℝ 2 θ (J ×ˢ U₀) :=
  ODE.contDiffOn_solutions (n := 2) (by norm_num) hU hU₀ hJ hJc hV hmaps hθ₀ hθ ht₀

/-- The flow of `x' = x` on `ℝ`: `θ (t, x) = exp t * x`. -/
noncomputable def linearFlow : ℝ × ℝ → ℝ := fun q ↦ Real.exp q.1 * q.2

theorem isIntegralCurveOn_linearFlow (x : ℝ) :
    IsIntegralCurveOn (fun t ↦ linearFlow (t, x)) (fun _ ↦ id) univ := fun t _ ↦
  ((Real.hasDerivAt_exp t).mul_const x).hasDerivWithinAt

-- For `x' = x`, the solution operator of the variational equation `w' = w` is `exp t • id`,
-- identified as the derivative of the flow in the initial point.
example (t x : ℝ) :
    ODE.linearSolutionOperator (fun q ↦ fderiv ℝ id (linearFlow q)) 0 (t, x) =
      Real.exp t • ContinuousLinearMap.id ℝ ℝ := by
  have h := ODE.hasFDerivAt_solutions_initial (U := univ) (U₀ := univ) (J := univ) (t₀ := 0)
    isOpen_univ isOpen_univ isOpen_univ ordConnected_univ contDiffOn_id (mapsTo_univ _ _)
    (fun x _ ↦ by simp [linearFlow]) (fun x _ ↦ isIntegralCurveOn_linearFlow x) (mem_univ 0)
    (mem_univ t) (mem_univ x)
  refine h.unique ?_
  have h2 : HasFDerivAt (fun y : ℝ ↦ Real.exp t • y) (Real.exp t • ContinuousLinearMap.id ℝ ℝ) x :=
    (hasFDerivAt_id x).const_smul (Real.exp t)
  simpa [linearFlow] using h2

-- The flow of `x' = x` is smooth, as a consequence of the general theorem.
example : ContDiffOn ℝ ∞ linearFlow (univ ×ˢ univ) :=
  ODE.contDiffOn_solutions (V := id) le_top isOpen_univ isOpen_univ isOpen_univ
    ordConnected_univ contDiffOn_id (mapsTo_univ _ _) (fun x _ ↦ by simp [linearFlow])
    (fun x _ ↦ isIntegralCurveOn_linearFlow x) (mem_univ 0)

-- Its derivative in the initial point solves the variational equation `w' = w`.
example (t x v : ℝ) :
    HasDerivAt (fun s ↦ fderiv ℝ (fun y ↦ linearFlow (s, y)) x v)
      (fderiv ℝ id (linearFlow (t, x)) (fderiv ℝ (fun y ↦ linearFlow (t, y)) x v)) t :=
  ODE.hasDerivAt_fderiv_solutions_apply (U := univ) (U₀ := univ) (J := univ) (t₀ := 0)
    isOpen_univ isOpen_univ isOpen_univ ordConnected_univ contDiffOn_id (mapsTo_univ _ _)
    (fun x _ ↦ by simp [linearFlow]) (fun x _ ↦ isIntegralCurveOn_linearFlow x) (mem_univ 0)
    (mem_univ t) (mem_univ x) v

-- The joint derivative of the flow `(t, x) ↦ exp t * x` at `(t, x)` is
-- `(τ, v) ↦ τ * exp t * x + exp t * v`.
example (t x : ℝ) :
    HasFDerivAt linearFlow
      (((1 : ℝ →L[ℝ] ℝ).smulRight (id (linearFlow (t, x)))).coprod
        (ODE.linearSolutionOperator (fun q ↦ fderiv ℝ id (linearFlow q)) 0 (t, x))) (t, x) :=
  ODE.hasFDerivAt_solutions (U := univ) (U₀ := univ) (J := univ) (t₀ := 0)
    isOpen_univ isOpen_univ isOpen_univ ordConnected_univ contDiffOn_id (mapsTo_univ _ _)
    (fun x _ ↦ by simp [linearFlow]) (fun x _ ↦ isIntegralCurveOn_linearFlow x) (mem_univ 0)
    (mem_univ t) (mem_univ x)

-- The flow of `x' = x` is `C¹`, directly from the `C¹` theorem.
example : ContDiffOn ℝ 1 linearFlow (univ ×ˢ univ) :=
  ODE.contDiffOn_one_solutions (V := id) isOpen_univ isOpen_univ isOpen_univ ordConnected_univ
    contDiffOn_id (mapsTo_univ _ _) (fun x _ ↦ by simp [linearFlow])
    (fun x _ ↦ isIntegralCurveOn_linearFlow x) (mem_univ 0)

end MathlibExtTest.Analysis.ODE.SmoothDependence
