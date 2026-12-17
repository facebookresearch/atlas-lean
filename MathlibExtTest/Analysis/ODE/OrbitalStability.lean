/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Topology.MetricSpace.Thickening
import MathlibExt.Analysis.ODE.OrbitalStability

/-!
# Tests for stability of a set and the first variational equation

* For a point `xs`, stability of the set `{xs}` is Lyapunov stability of `xs` (`IsLyapunovStable`).
* The empty set and the whole space are stable for every field. For the zero field, whose forward
  solutions are constant on `[0, ∞)`, every set is stable.
* A periodic orbit: in a finite-dimensional real inner product space, for a field `f` with
  `⟪y, f y⟫ = 0` for every `y`, forward solutions keep their norm, and every sphere centred at `0`
  is stable. For `z' = i z` on `ℂ`, whose solutions run around circles, the unit circle is stable.
* For a continuous linear field `A`, the first variational equation along any curve is `v' = A v`.
  The zero curve solves the first variational equation along any curve, and sums and real
  multiples of solutions are solutions.
* For `f(x) = x²` on `ℝ` along the constant curve `1`, where `Df(1)` is multiplication by `2`, the
  curve `t ↦ exp(2t)` solves the first variational equation.
-/

namespace MathlibExtTest.Analysis.ODE.OrbitalStability

open Set Filter Topology Metric MathlibExt.Analysis.ODE

section Stability

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/- For a point, stability of the set `{xs}` is Lyapunov stability of `xs`. -/
theorem isLyapunovStableSet_singleton_iff (f : E → E) (xs : E) :
    IsLyapunovStableSet f {xs} ↔ IsLyapunovStable f xs := by
  simp only [IsLyapunovStableSet, nhdsSet_singleton]
  constructor
  · intro h ε hε
    obtain ⟨V, hV, -, hsol⟩ := h (ball xs ε) (ball_mem_nhds xs hε)
    obtain ⟨r, hr, hrV⟩ := Metric.mem_nhds_iff.1 hV
    refine ⟨r, hr, fun x hx h0 t ht => ?_⟩
    have hx0 : x 0 ∈ V := hrV (by rwa [mem_ball, dist_eq_norm])
    simpa [mem_ball, dist_eq_norm] using hsol x hx hx0 t ht
  · intro h U hU
    obtain ⟨ε, hε, hεU⟩ := Metric.mem_nhds_iff.1 hU
    obtain ⟨r, hr, hsol⟩ := h ε hε
    refine ⟨ball xs (min r ε), ball_mem_nhds xs (lt_min hr hε),
      (ball_subset_ball (min_le_right _ _)).trans hεU, fun x hx h0 t ht => hεU ?_⟩
    rw [mem_ball, dist_eq_norm] at h0 ⊢
    exact hsol x hx (h0.trans_le (min_le_left _ _)) t ht

theorem isLyapunovStableSet_empty (f : E → E) : IsLyapunovStableSet f ∅ :=
  fun _ _ => ⟨∅, by simp [nhdsSet_empty], empty_subset _, fun _ _ h0 => by simp at h0⟩

theorem isLyapunovStableSet_univ (f : E → E) : IsLyapunovStableSet f univ := by
  intro U hU
  rw [nhdsSet_univ, Filter.mem_top] at hU
  subst hU
  exact ⟨univ, univ_mem, subset_rfl, fun _ _ _ _ _ => mem_univ _⟩

/- A forward solution of `x' = 0` is constant on `[0, ∞)`. -/
theorem eq_of_isForwardSolution_zero {x : ℝ → E} (hx : IsForwardSolution (0 : E → E) x) {t : ℝ}
    (ht : 0 ≤ t) : x t = x 0 := by
  have hd : ∀ s ∈ Icc (0 : ℝ) t, HasDerivAt x 0 s := fun s hs => by simpa using hx s hs.1
  exact constant_of_has_deriv_right_zero
    (fun s hs => (hd s hs).continuousAt.continuousWithinAt)
    (fun s hs => (hd s (Ico_subset_Icc_self hs)).hasDerivWithinAt) t ⟨ht, le_rfl⟩

/- For the zero field, every set is stable. -/
theorem isLyapunovStableSet_zero (Γ : Set E) : IsLyapunovStableSet (0 : E → E) Γ :=
  fun U hU => ⟨U, hU, subset_rfl, fun x hx h0 t ht => by rwa [eq_of_isForwardSolution_zero hx ht]⟩

end Stability

section Sphere

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

omit [FiniteDimensional ℝ F] in
/- If `⟪y, f y⟫ = 0` for every `y`, forward solutions keep their norm. -/
theorem norm_eq_of_inner_eq_zero {f : F → F} (hf : ∀ y, inner ℝ y (f y) = 0) {x : ℝ → F}
    (hx : IsForwardSolution f x) {t : ℝ} (ht : 0 ≤ t) : ‖x t‖ = ‖x 0‖ := by
  have hd : ∀ s ∈ Icc (0 : ℝ) t, HasDerivAt (fun s => inner ℝ (x s) (x s)) 0 s := by
    intro s hs
    have h1 : inner ℝ (f (x s)) (x s) = (0 : ℝ) := by rw [real_inner_comm]; exact hf _
    simpa [hf (x s), h1] using (hx s hs.1).inner ℝ (hx s hs.1)
  have h := constant_of_has_deriv_right_zero
    (fun s hs => (hd s hs).continuousAt.continuousWithinAt)
    (fun s hs => (hd s (Ico_subset_Icc_self hs)).hasDerivWithinAt) t ⟨ht, le_rfl⟩
  simp only [real_inner_self_eq_norm_sq] at h
  have := congrArg Real.sqrt h
  simpa [Real.sqrt_sq (norm_nonneg _)] using this

/- If `⟪y, f y⟫ = 0` for every `y`, every sphere centred at `0` is stable: the solutions keep
their norm, and a thin shell around a sphere is a neighborhood of it. -/
theorem isLyapunovStableSet_sphere {f : F → F} (hf : ∀ y, inner ℝ y (f y) = 0) (r : ℝ) :
    IsLyapunovStableSet f (sphere (0 : F) r) := by
  intro U hU
  rcases (sphere (0 : F) r).eq_empty_or_nonempty with he | ⟨z₀, hz₀⟩
  · rw [he]
    exact ⟨∅, by simp [nhdsSet_empty], empty_subset _, fun _ _ h0 => by simp at h0⟩
  obtain ⟨W, hWo, hsW, hWU⟩ := mem_nhdsSet_iff_exists.1 hU
  obtain ⟨δ, hδ, hδW⟩ := (isCompact_sphere (0 : F) r).exists_thickening_subset_open hWo hsW
  have hr : 0 ≤ r := by
    rw [mem_sphere_zero_iff_norm] at hz₀
    rw [← hz₀]
    exact norm_nonneg _
  have hsub : {y : F | |‖y‖ - r| < δ} ⊆ U := by
    intro y hy
    refine hWU (hδW (mem_thickening_iff.2 ?_))
    by_cases hy0 : y = 0
    · refine ⟨z₀, hz₀, ?_⟩
      rw [mem_sphere_zero_iff_norm] at hz₀
      have hy' : |‖y‖ - r| < δ := hy
      rw [hy0, norm_zero, zero_sub, abs_neg, abs_of_nonneg hr] at hy'
      rwa [hy0, dist_comm, dist_zero_right, hz₀]
    · have hn : ‖y‖ ≠ 0 := norm_ne_zero_iff.2 hy0
      refine ⟨(r / ‖y‖) • y, ?_, ?_⟩
      · rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_div, abs_norm,
          abs_of_nonneg hr, div_mul_cancel₀ _ hn]
      · have hyz : y - (r / ‖y‖) • y = ((‖y‖ - r) / ‖y‖) • y := by
          rw [sub_div, div_self hn, sub_smul, one_smul]
        rw [dist_eq_norm, hyz, norm_smul, Real.norm_eq_abs, abs_div, abs_norm,
          div_mul_cancel₀ _ hn]
        exact hy
  refine ⟨{y : F | |‖y‖ - r| < δ}, ?_, hsub, fun x hx h0 t ht => hsub ?_⟩
  · refine (isOpen_lt (continuous_norm.sub continuous_const).abs continuous_const).mem_nhdsSet.2 ?_
    intro y hy
    rw [mem_sphere_zero_iff_norm] at hy
    simp [hy, hδ]
  · have h0' : |‖x 0‖ - r| < δ := h0
    show |‖x t‖ - r| < δ
    rwa [norm_eq_of_inner_eq_zero hf hx ht]

/- For `z' = i z` on `ℂ`, the unit circle, around which the solutions run, is stable. -/
example : IsLyapunovStableSet (fun z : ℂ => Complex.I * z) (sphere 0 1) := by
  refine isLyapunovStableSet_sphere (fun z => ?_) 1
  simp [Complex.inner, Complex.mul_re, Complex.mul_im]
  ring

end Sphere

section Variational

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/- For a continuous linear field `A`, the first variational equation along any curve is
`v' = A v`. -/
theorem isVariationalSolution_continuousLinearMap_iff (A : E →L[ℝ] E) (γ v : ℝ → E) :
    IsVariationalSolution A γ v ↔ ∀ t, HasDerivAt v (A (v t)) t := by
  simp only [IsVariationalSolution, ContinuousLinearMap.fderiv]

theorem isVariationalSolution_zero (f : E → E) (γ : ℝ → E) : IsVariationalSolution f γ 0 := by
  intro t
  rw [Pi.zero_apply, map_zero]
  exact hasDerivAt_const t (0 : E)

theorem IsVariationalSolution.add {f : E → E} {γ v w : ℝ → E} (hv : IsVariationalSolution f γ v)
    (hw : IsVariationalSolution f γ w) : IsVariationalSolution f γ (v + w) :=
  fun t => by simpa using (hv t).add (hw t)

theorem IsVariationalSolution.const_smul {f : E → E} {γ v : ℝ → E} (c : ℝ)
    (hv : IsVariationalSolution f γ v) : IsVariationalSolution f γ (c • v) :=
  fun t => by simpa using (hv t).const_smul c

/- For `f(x) = x²` along the constant curve `1`, `Df(1)` is multiplication by `2`, and
`t ↦ exp(2t)` solves `v' = 2 v`. -/
example : IsVariationalSolution (fun x : ℝ => x ^ 2) (fun _ => 1) (fun t => Real.exp (2 * t)) := by
  intro t
  rw [(hasDerivAt_pow 2 (1 : ℝ)).hasFDerivAt.fderiv]
  simp only [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
  convert ((hasDerivAt_id t).const_mul (2 : ℝ)).exp using 1 <;> norm_num [id]

end Variational

end MathlibExtTest.Analysis.ODE.OrbitalStability
