/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import MathlibExt.NumberTheory.MaynardSieve.Defs
public import MathlibExt.NumberTheory.PrimeCounting.BombieriVinogradovDefs
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Const
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Analytic properties of smooth Maynard profiles

A smooth Maynard profile `F : ℝ^k → ℝ`
(`MathlibExt.NumberTheory.MaynardSieve.IsSmoothMaynardProfile`) is infinitely differentiable with
closed support inside the interior of Maynard's simplex `R_k = {x ∈ [0, ∞)^k : x₁ + ⋯ + x_k ≤ 1}`.
This file records the elementary analytic facts about such profiles used in the proof of Maynard's
Proposition 4.1:

* `IsSmoothMaynardProfile.exists_margin`: the support of `F` stays a positive distance `η` inside
  `R_k`, so `F x ≠ 0` forces `η ≤ x i` for every `i` and `∑ i, x i ≤ 1 - η`;
* `IsSmoothMaynardProfile.exists_abs_le`, `IsSmoothMaynardProfile.exists_abs_fderiv_le`: `F` and
  its partial derivatives are bounded;
* `IsSmoothMaynardProfile.exists_slice_variation_le`: the total variation on `[0, 1]` of the
  restriction of `F` to a coordinate line is bounded independently of the line.

Source: J. Maynard, *Small gaps between primes*, Ann. of Math. 181 (2015), 383-413
(numbering of arXiv:1311.4600v3), Proposition 4.1 and Section 6.
-/

@[expose] public section

namespace MathlibExt.NumberTheory.MaynardSieve

open Set MathlibExt.NumberTheory.GPYMaynard MathlibExt.NumberTheory.MaynardSieve
open MetaMathlibExt.NumberTheory.PrimeCounting

variable {k : ℕ} {F : (Fin k → ℝ) → ℝ}

/-- **Maynard's simplex is bounded.** Every point of
`R_k = {x ∈ [0, ∞)^k : x₁ + ⋯ + x_k ≤ 1}` lies in the closed unit ball of the sup norm. -/
private theorem isBounded_maynardSimplex (k : ℕ) : Bornology.IsBounded (maynardSimplex k) := by
  rw [Metric.isBounded_iff_subset_closedBall 0]
  refine ⟨1, fun x hx => ?_⟩
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
  intro i
  rw [Real.norm_of_nonneg (hx.1 i)]
  exact (Finset.single_le_sum (fun j _ => hx.1 j) (Finset.mem_univ i)).trans hx.2

/-- **A function on `ℝ^α` of class `C¹` with compact support has bounded directional
derivatives.** For every direction `v` there is `C` with `|DG(x) v| ≤ C` for all `x`. -/
theorem exists_abs_fderiv_apply_le {α : Type*} [Fintype α] {G : (α → ℝ) → ℝ}
    (hG : ContDiff ℝ 1 G) (hc : HasCompactSupport G) (v : α → ℝ) :
    ∃ C, ∀ x, |fderiv ℝ G x v| ≤ C :=
  ((hG.continuous_fderiv one_ne_zero).clm_apply continuous_const).bounded_above_of_compact_support
    ((hc.fderiv (𝕜 := ℝ)).comp_left (g := fun L : (α → ℝ) →L[ℝ] ℝ => L v) rfl)

private theorem hasDerivAt_comp_update {α : Type*} [Fintype α] [DecidableEq α]
    {G : (α → ℝ) → ℝ} (hG : ContDiff ℝ 1 G) (x : α → ℝ) (j : α) (t : ℝ) :
    HasDerivAt (fun t => G (Function.update x j t))
      (fderiv ℝ G (Function.update x j t) (Pi.single j 1)) t :=
  ((hG.differentiable one_ne_zero) _).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_update x j t)

/-- **Uniformly bounded variation along coordinate lines.** If `G : ℝ^α → ℝ` is of class `C¹`
with compact support, then for every coordinate `j` there is `K` such that for every `x`,
`∫₀¹ |d/dt G(x with j-th coordinate t)| dt ≤ K`. -/
theorem exists_integral_abs_deriv_update_le {α : Type*} [Fintype α] [DecidableEq α]
    {G : (α → ℝ) → ℝ} (hG : ContDiff ℝ 1 G) (hc : HasCompactSupport G) (j : α) :
    ∃ K, ∀ x, ∫ t in (0 : ℝ)..1, |deriv (fun t => G (Function.update x j t)) t| ≤ K := by
  obtain ⟨C, hC⟩ := exists_abs_fderiv_apply_le hG hc (Pi.single j 1)
  refine ⟨C, fun x => (le_abs_self _).trans ?_⟩
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 1) (C := C)
    (f := fun t => |deriv (fun t => G (Function.update x j t)) t|) fun t _ => by
      rw [Real.norm_eq_abs, abs_abs, (hasDerivAt_comp_update hG x j t).deriv]
      exact hC _
  simpa using this

namespace IsSmoothMaynardProfile

/-- **A smooth Maynard profile has compact support.** Its closed support is closed and contained
in the bounded simplex `R_k`. -/
private theorem hasCompactSupport (hF : IsSmoothMaynardProfile k F) : HasCompactSupport F :=
  Metric.isCompact_of_isClosed_isBounded (isClosed_tsupport F)
    ((isBounded_maynardSimplex k).subset (hF.2.1.trans interior_subset))

/-- **A smooth Maynard profile is `Cⁿ` for every finite `n`.** -/
theorem contDiff (hF : IsSmoothMaynardProfile k F) {n : ℕ∞} : ContDiff ℝ n F :=
  hF.1.of_le (by exact_mod_cast le_top)

private theorem dist_add_single_lt {x : Fin k → ℝ} {δ c : ℝ} (i : Fin k) (hc : |c| < δ) :
    dist (x + Pi.single i c) x < δ := by
  rw [dist_eq_norm, add_sub_cancel_left]
  refine lt_of_le_of_lt ((pi_norm_le_iff_of_nonneg (abs_nonneg c)).2 fun j => ?_) hc
  by_cases h : j = i
  · subst h; simp
  · simp [h]

/-- **Support margin.** If `F` is a smooth Maynard profile, there is `η > 0` such that
`F x ≠ 0` implies `η ≤ x i` for every `i` and `x₁ + ⋯ + x_k ≤ 1 - η`: the compact support of `F`
lies at positive distance from the complement of the interior of `R_k`. -/
theorem exists_margin (hF : IsSmoothMaynardProfile k F) :
    ∃ η > 0, ∀ x, F x ≠ 0 → (∀ i, η ≤ x i) ∧ ∑ i, x i ≤ 1 - η := by
  obtain ⟨δ, hδ, hsub⟩ :=
    (hasCompactSupport hF).exists_thickening_subset_open isOpen_interior hF.2.1
  refine ⟨min (δ / 2) (1 / 2), by positivity, fun x hx => ?_⟩
  have hxs : x ∈ tsupport F := subset_tsupport F hx
  have key : ∀ (i : Fin k) (c : ℝ), |c| < δ → x + Pi.single i c ∈ maynardSimplex k :=
    fun i c hc => interior_subset
      (hsub (Metric.mem_thickening_iff.2 ⟨x, hxs, dist_add_single_lt i hc⟩))
  have hc : |δ / 2| < δ := by rw [abs_of_pos (by positivity)]; linarith
  have hc' : |-(δ / 2)| < δ := by rwa [abs_neg]
  refine ⟨fun i => ?_, ?_⟩
  · have := (key i _ hc').1 i
    simp only [Pi.add_apply, Pi.single_eq_same] at this
    exact (min_le_left _ _).trans (by linarith)
  · rcases isEmpty_or_nonempty (Fin k) with hk | ⟨⟨i⟩⟩
    · simp only [Finset.univ_eq_empty, Finset.sum_empty, sub_nonneg]
      exact (min_le_right _ _).trans (by norm_num)
    · have := (key i _ hc).2
      simp only [Pi.add_apply, Finset.sum_add_distrib, Finset.sum_pi_single', Finset.mem_univ,
        ite_true] at this
      linarith [min_le_left (δ / 2) (1 / 2)]

/-- **Support of a smooth Maynard profile.** If `F x ≠ 0` then every coordinate of `x` is
positive and `x₁ + ⋯ + x_k < 1`. -/
theorem pos_and_sum_lt_one (hF : IsSmoothMaynardProfile k F) {x : Fin k → ℝ} (hx : F x ≠ 0) :
    (∀ i, 0 < x i) ∧ ∑ i, x i < 1 := by
  obtain ⟨η, hη, h⟩ := exists_margin hF
  exact ⟨fun i => hη.trans_le ((h x hx).1 i), (h x hx).2.trans_lt (by linarith)⟩

/-- If `F x ≠ 0` for a smooth Maynard profile `F`, each coordinate of `x` is at most the sum of
all coordinates. -/
private theorem le_sum_of_ne_zero (hF : IsSmoothMaynardProfile k F) {x : Fin k → ℝ} (hx : F x ≠ 0)
    (i : Fin k) : x i ≤ ∑ j, x j :=
  Finset.single_le_sum (fun j _ => ((pos_and_sum_lt_one hF hx).1 j).le) (Finset.mem_univ i)

/-- **A smooth Maynard profile vanishes when a coordinate is nonpositive.** -/
theorem apply_eq_zero_of_nonpos (hF : IsSmoothMaynardProfile k F) {x : Fin k → ℝ} {i : Fin k}
    (hi : x i ≤ 0) : F x = 0 := by
  by_contra hx
  exact (hi.trans_lt ((pos_and_sum_lt_one hF hx).1 i)).false

/-- **A smooth Maynard profile vanishes when a coordinate is at least `1`.** -/
theorem apply_eq_zero_of_one_le (hF : IsSmoothMaynardProfile k F) {x : Fin k → ℝ} {i : Fin k}
    (hi : 1 ≤ x i) : F x = 0 := by
  by_contra hx
  linarith [le_sum_of_ne_zero hF hx i, (pos_and_sum_lt_one hF hx).2]

/-- **A smooth Maynard profile is supported in the unit cube.** If `F x ≠ 0` then
`x ∈ [0, 1]^k`. -/
private theorem mem_Icc_of_ne_zero (hF : IsSmoothMaynardProfile k F) {x : Fin k → ℝ}
    (hx : F x ≠ 0) :
    x ∈ Icc 0 1 :=
  ⟨fun i => ((pos_and_sum_lt_one hF hx).1 i).le, fun i =>
    (le_sum_of_ne_zero hF hx i).trans (pos_and_sum_lt_one hF hx).2.le⟩

/-- **A smooth Maynard profile is bounded:** there is `C` with `|F x| ≤ C` for all `x`. -/
theorem exists_abs_le (hF : IsSmoothMaynardProfile k F) : ∃ C, ∀ x, |F x| ≤ C :=
  hF.1.continuous.bounded_above_of_compact_support (hasCompactSupport hF)

/-- **The square of a smooth Maynard profile is bounded:** there is `C` with `|F(x)²| ≤ C` for
all `x`. -/
private theorem exists_abs_sq_le (hF : IsSmoothMaynardProfile k F) : ∃ C, ∀ x, |F x ^ 2| ≤ C := by
  obtain ⟨C, hC⟩ := exists_abs_le hF
  exact ⟨C ^ 2, fun x => by
    rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hC x) 2⟩

/-- **The square of a smooth Maynard profile is `C¹`.** -/
theorem contDiff_sq (hF : IsSmoothMaynardProfile k F) : ContDiff ℝ 1 (fun x => F x ^ 2) :=
  (contDiff hF).pow 2

/-- **The partial derivatives of a smooth Maynard profile are bounded:** for every `i` there is
`C` with `|∂F/∂xᵢ (x)| ≤ C` for all `x`. -/
private theorem exists_abs_fderiv_le (hF : IsSmoothMaynardProfile k F) (i : Fin k) :
    ∃ C, ∀ x, |fderiv ℝ F x (Pi.single i 1)| ≤ C :=
  exists_abs_fderiv_apply_le (contDiff hF) (hasCompactSupport hF) _

/-- **Coordinate slices of a smooth Maynard profile are `C¹`:** for all `x` and `m`, the function
`t ↦ F(x₁, …, x_{m-1}, t, x_{m+1}, …, x_k)` is `C¹`. -/
theorem contDiff_slice (hF : IsSmoothMaynardProfile k F) (x : Fin k → ℝ) (m : Fin k) :
    ContDiff ℝ 1 (fun t => F (Function.update x m t)) :=
  (contDiff hF).comp (contDiff_update 1 x m)

/-- **Coordinate slices vanish for `t ≥ 1`:** `F(x₁, …, x_{m-1}, t, x_{m+1}, …, x_k) = 0` when
`1 ≤ t`. -/
theorem slice_eq_zero_of_one_le (hF : IsSmoothMaynardProfile k F) (x : Fin k → ℝ) (m : Fin k)
    {t : ℝ} (ht : 1 ≤ t) : F (Function.update x m t) = 0 :=
  apply_eq_zero_of_one_le hF (i := m) (by simpa using ht)

/-- **Coordinate slices vanish for `t ≤ 0`:** `F(x₁, …, x_{m-1}, t, x_{m+1}, …, x_k) = 0` when
`t ≤ 0`. -/
private theorem slice_eq_zero_of_nonpos (hF : IsSmoothMaynardProfile k F) (x : Fin k → ℝ)
    (m : Fin k)
    {t : ℝ} (ht : t ≤ 0) : F (Function.update x m t) = 0 :=
  apply_eq_zero_of_nonpos hF (i := m) (by simpa using ht)

/-- **Uniformly bounded variation of coordinate slices.** For every `m` there is `K` such that
for every `x`,
`∫₀¹ |d/dt F(x₁, …, x_{m-1}, t, x_{m+1}, …, x_k)| dt ≤ K`. -/
theorem exists_slice_variation_le (hF : IsSmoothMaynardProfile k F) (m : Fin k) :
    ∃ K, ∀ x, ∫ t in (0 : ℝ)..1, |deriv (fun t => F (Function.update x m t)) t| ≤ K :=
  exists_integral_abs_deriv_update_le (contDiff hF) (hasCompactSupport hF) m

/-- **Maynard's `I_k` as an integral over all of `ℝ^k`.** For a smooth Maynard profile `F`,
`∫_{ℝ^k} F(x)² dx = I_k(F)`, since `F` vanishes off `[0, 1]^k`. -/
private theorem integral_sq (hF : IsSmoothMaynardProfile k F) :
    ∫ x, F x ^ 2 = maynardI k F := by
  rw [maynardI, MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero]
  intro x hx
  by_contra h
  exact hx (mem_Icc_of_ne_zero hF (by simpa using h))

end IsSmoothMaynardProfile

/-- **Maynard's `I_k` over the unit cube written with constant bounds.**
`∫_{[0,1]^k} F(x)² dx = I_k(F)`, the cube written as `Icc 0 (fun _ => 1)`. -/
theorem setIntegral_sq_eq_maynardI (F : (Fin k → ℝ) → ℝ) :
    ∫ x in Icc (0 : Fin k → ℝ) (fun _ => 1), F x ^ 2 = maynardI k F := rfl

end MathlibExt.NumberTheory.MaynardSieve
