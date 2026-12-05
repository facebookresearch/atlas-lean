/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import MathlibExt.Analysis.ODE.VariationalEquation

@[expose] public section

open Set Metric
open scoped NNReal

namespace MathlibExtTest.Analysis.ODE.VariationalEquation

/-- The flow `θ (t, x) = exp t * x` of the field `y ↦ y` on `ℝ`. -/
noncomputable def expFlow (q : ℝ × ℝ) : ℝ := Real.exp q.1 * q.2

theorem expFlow_isIntegralCurveOn (x : ℝ) :
    IsIntegralCurveOn (fun t ↦ expFlow (t, x)) (fun _ ↦ id) univ := fun t _ ↦ by
  simpa [expFlow] using (Real.hasDerivAt_exp t).mul_const x

theorem id_locallyLipschitzOn : LocallyLipschitzOn (univ : Set ℝ) id :=
  (contDiff_id (𝕜 := ℝ)).contDiffOn.locallyLipschitzOn_of_isOpen isOpen_univ

-- Continuous dependence for a `C¹` field, recovering the continuity of `(t, x) ↦ exp t * x`.
example : ContinuousOn expFlow (univ ×ˢ univ) :=
  ODE.continuousOn_solutions_of_contDiffOn (U := univ) (V := id) (t₀ := 0) isOpen_univ
    isOpen_univ ordConnected_univ contDiff_id.contDiffOn (mapsTo_univ _ _)
    (fun x _ ↦ by simp [expFlow]) (fun x _ ↦ expFlow_isIntegralCurveOn x) (mem_univ 0)

-- The same for a locally Lipschitz field, on a bounded interval and a set of initial points
-- that is not open.
example : ContinuousOn expFlow (Ioo (-1) 2 ×ˢ ({0, 1} : Set ℝ)) :=
  ODE.continuousOn_solutions_of_locallyLipschitzOn (U := univ) (V := id) (t₀ := 0) isOpen_univ
    isOpen_Ioo ordConnected_Ioo id_locallyLipschitzOn (mapsTo_univ _ _)
    (fun x _ ↦ by simp [expFlow])
    (fun x _ ↦ (expFlow_isIntegralCurveOn x).mono (subset_univ _)) (by norm_num)

-- The localisation box around `(1, 0)`.
example : ∃ a b r : ℝ, ∃ C : Set ℝ, ∃ L : ℝ≥0, Icc a b ⊆ univ ∧ (0 : ℝ) ∈ Ioo a b ∧
    (1 : ℝ) ∈ Ioo a b ∧ 0 < r ∧ IsCompact C ∧ C ⊆ univ ∧
    MapsTo expFlow (Icc a b ×ˢ (closedBall 0 r ∩ univ)) C ∧
    ∀ s ∈ Icc a b, LipschitzOnWith L (fun x ↦ expFlow (s, x)) (closedBall 0 r ∩ univ) :=
  ODE.exists_box_lipschitzOnWith_solutions isOpen_univ isOpen_univ ordConnected_univ
    id_locallyLipschitzOn (mapsTo_univ _ _) (fun x _ ↦ by simp [expFlow])
    (fun x _ ↦ expFlow_isIntegralCurveOn x) (mem_univ 0) (mem_univ 1) (mem_univ 0)

-- Edge case: with no initial points the conclusion is about the empty set.
example (θ : ℝ × ℝ → ℝ) : ContinuousOn θ (univ ×ˢ (∅ : Set ℝ)) :=
  ODE.continuousOn_solutions_of_locallyLipschitzOn (U := univ) (V := id) (t₀ := 0) isOpen_univ
    isOpen_univ ordConnected_univ id_locallyLipschitzOn (by simp) (by simp)
    (by simp) (mem_univ 0)

-- A `C¹` map on an open set is locally Lipschitz there.
example : LocallyLipschitzOn (Ioi (0 : ℝ)) fun x ↦ Real.exp (x ^ 2) :=
  (by fun_prop : ContDiff ℝ 1 fun x : ℝ ↦ Real.exp (x ^ 2)).contDiffOn.locallyLipschitzOn_of_isOpen
    isOpen_Ioi

-- Joint continuity of a parametric primitive on a box.
example : ContinuousOn (fun q : ℝ × ℝ ↦ ∫ s in (0 : ℝ)..q.1, s * q.2) (Icc 0 1 ×ˢ univ) :=
  intervalIntegral.continuousOn_primitive_Icc_prod (f := fun p : ℝ × ℝ ↦ p.1 * p.2)
    (by norm_num) (continuous_fst.mul continuous_snd).continuousOn

-- With zero coefficient the solution operator is the identity.
example (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (x : ℝ) :
    ODE.linearSolutionOperator (fun _ : ℝ × ℝ ↦ (0 : ℝ →L[ℝ] ℝ)) 0 (t, x) =
      ContinuousLinearMap.id ℝ ℝ := by
  rw [ODE.linearSolutionOperator_eq_add_integral (by norm_num) ht continuousOn_const]
  simp

-- The initial condition holds for every coefficient.
example (A : ℝ × Unit → ℝ →L[ℝ] ℝ) (v : ℝ) :
    ODE.linearSolutionOperator A 3 (3, ()) v = v := by
  simp

-- Joint continuity, on a non-compact parameter set, and the bound `exp (M |t - t₀|)`, for a
-- continuous coefficient.
example (A : ℝ × ℝ → ℝ →L[ℝ] ℝ) (hA : Continuous A) :
    ContinuousOn (ODE.linearSolutionOperator A 0) (Icc (-1) 1 ×ˢ univ) :=
  ODE.continuousOn_linearSolutionOperator (by norm_num) hA.continuousOn

-- Uniform convergence of the Picard iterates on a compact parameter set.
example (A : ℝ × ℝ → ℝ →L[ℝ] ℝ) (hA : Continuous A) :
    TendstoUniformlyOn (fun m ↦ ODE.linearPicardIterate A 0 m) (ODE.linearSolutionOperator A 0)
      Filter.atTop (Icc (-1) 1 ×ˢ closedBall 0 1) :=
  ODE.tendstoUniformlyOn_linearPicardIterate (isCompact_closedBall 0 1) (by norm_num)
    hA.continuousOn

example (A : ℝ × ℝ → ℝ →L[ℝ] ℝ) (hA : Continuous A) (hA1 : ∀ q, ‖A q‖ ≤ 1) (t x : ℝ)
    (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖ODE.linearSolutionOperator A 0 (t, x)‖ ≤ Real.exp |t| := by
  simpa using ODE.norm_linearSolutionOperator_le (a := 0) (b := 1) (t₀ := 0) (by norm_num) ht
    (hA.comp (continuous_id.prodMk continuous_const)).continuousOn fun s _ ↦ hA1 (s, x)

-- The solution operator applied to a vector solves the linear equation.
example (A : ℝ × ℝ → ℝ →L[ℝ] ℝ) (hA : Continuous A) (x v : ℝ) :
    HasDerivAt (fun s ↦ ODE.linearSolutionOperator A 0 (s, x) v)
      (A (1 / 2, x) (ODE.linearSolutionOperator A 0 (1 / 2, x) v)) (1 / 2) :=
  ODE.hasDerivAt_linearSolutionOperator_apply (a := 0) (b := 1) (by norm_num) (by norm_num)
    (hA.comp (continuous_id.prodMk continuous_const)).continuousOn v

end MathlibExtTest.Analysis.ODE.VariationalEquation
