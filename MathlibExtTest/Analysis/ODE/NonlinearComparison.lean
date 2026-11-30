/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import MathlibExt.Analysis.ODE.NonlinearComparison

@[expose] public section

open Set
open scoped NNReal

namespace MathlibExtTest.Analysis.ODE.NonlinearComparison

-- A constant majorant `f = c` gives the linear growth bound `‖u t‖ ≤ ‖u t₀‖ + c |t - t₀|`, in
-- any real normed space and on any interval.
example {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {J : Set ℝ} (hJ : J.OrdConnected)
    {u u' : ℝ → E} (hu : ∀ t ∈ J, HasDerivWithinAt u (u' t) J t) {c : ℝ} (hc : 0 ≤ c)
    (hbound : ∀ t ∈ J, ‖u' t‖ ≤ c) {t₀ : ℝ} (ht₀ : t₀ ∈ J) :
    ∀ t ∈ J, ‖u t‖ ≤ ‖u t₀‖ + c * |t - t₀| := by
  have h := norm_le_comp_abs_sub_of_norm_deriv_le_comp_norm (f := fun _ ↦ c) (K := 0)
    (v := fun s ↦ ‖u t₀‖ + c * s) hJ hu (LipschitzWith.const c).lipschitzOnWith hbound
    (fun t _ ↦ by simpa using ((hasDerivAt_id t).const_mul c).const_add ‖u t₀‖ |>.hasDerivWithinAt)
    (fun t (ht : 0 ≤ t) ↦ by positivity) ht₀ (by simp)
  exact h

-- The exponential: `‖u'‖ ≤ ‖u‖` with `u 0 = 1` gives `|exp t| ≤ exp |t|` in both directions.
example (t : ℝ) : ‖Real.exp t‖ ≤ Real.exp |t - 0| :=
  norm_le_comp_abs_sub_of_norm_deriv_le_comp_norm (J := univ) (u := Real.exp) (u' := Real.exp)
    (f := id) (K := 1) (v := Real.exp) ordConnected_univ
    (fun t _ ↦ (Real.hasDerivAt_exp t).hasDerivWithinAt) LipschitzWith.id.lipschitzOnWith
    (fun t _ ↦ le_rfl) (fun t _ ↦ (Real.hasDerivAt_exp t).hasDerivWithinAt)
    (fun t _ ↦ (Real.exp_pos t).le) (mem_univ 0) (by simp) t (mem_univ t)

-- The forward form on `[a, b]`: a curve whose derivative vanishes keeps its norm below `‖u a‖`.
example {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {u : ℝ → E} {a b : ℝ}
    (hu : ContinuousOn u (Icc a b)) (hu' : ∀ t ∈ Ico a b, HasDerivWithinAt u 0 (Ici t) t) :
    ∀ t ∈ Icc a b, ‖u t‖ ≤ ‖u a‖ :=
  norm_le_of_norm_deriv_right_le_comp_norm (u' := fun _ ↦ 0) (f := fun _ ↦ 0) (K := 0)
    (v := fun _ ↦ ‖u a‖) hu hu' (LipschitzWith.const 0).lipschitzOnWith (fun t _ ↦ by simp)
    continuousOn_const (fun t _ ↦ hasDerivWithinAt_const _ _ _) (fun t _ ↦ norm_nonneg _) le_rfl

-- Edge case: on a one-point interval the estimate is the initial inequality.
example {u u' : ℝ → ℝ} {f v : ℝ → ℝ} {K : ℝ≥0} (hf : LipschitzOnWith K f (Ici 0))
    (hineq : ‖u' 5‖ ≤ f ‖u 5‖)
    (hv : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt v (f (v t)) (Ici 0) t)
    (hv0 : ∀ t ∈ Ici (0 : ℝ), 0 ≤ v t) (hvu : ‖u 5‖ ≤ v 0) :
    ‖u 5‖ ≤ v |5 - 5| :=
  norm_le_comp_abs_sub_of_norm_deriv_le_comp_norm (J := {5}) ordConnected_singleton
    (fun t ht ↦ by
      rw [mem_singleton_iff.mp ht]
      exact HasFDerivWithinAt.singleton) hf
    (fun t ht ↦ by rwa [mem_singleton_iff.mp ht]) hv hv0 rfl hvu 5 rfl

end MathlibExtTest.Analysis.ODE.NonlinearComparison
