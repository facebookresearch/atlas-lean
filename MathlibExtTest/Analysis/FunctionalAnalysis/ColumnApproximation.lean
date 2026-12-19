/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.FunctionalAnalysis.ColumnApproximation
import Mathlib.Analysis.SpecificLimits.Basic

open Set Filter Metric MathlibExt.ColumnApproximation
open scoped Topology ENNReal lp

namespace ColumnApproximationTest

noncomputable section

private abbrev B := lp (fun _ : ℝ ↦ ℝ) ∞
private abbrev A := ℓ¹(ℝ, ℝ)
private def inclusion : A →L[ℝ] B :=
  (lp.linearMapOfLE ℝ _ (show (1 : ℝ≥0∞) ≤ ∞ from le_top)).mkContinuous 1 fun x ↦ by
    rw [one_mul]; apply lp.norm_le_of_forall_le (norm_nonneg _)
    exact fun i ↦ lp.norm_apply_le_norm one_ne_zero x i
private abbrev col (i : ℝ) := inclusion (lp.single 1 i 1)
private lemma col_val (i j : ℝ) : col i j = if j = i then 1 else 0 := by
  change (lp.single 1 i (1 : ℝ) : A) j = _; simp only [lp.single_apply, Pi.single_apply]
private def half : B :=
  ⟨fun _ ↦ 1/2, memℓp_infty_iff.mpr ⟨1, fun _ ⟨i,e⟩ ↦ e ▸ (by norm_num)⟩⟩
private lemma radius (i : ℝ) : dist (col i) half ≤ 1/2 := by
  rw [dist_eq_norm]; apply lp.norm_le_of_forall_le (by norm_num); intro j
  change ‖col i j - (1/2 : ℝ)‖ ≤ _; rw [col_val]; split_ifs <;> norm_num
private abbrev compactSet {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  {S : ℓ¹(ι, ℝ) →L[ℝ] E | IsCompactOperator S}

private lemma separated_lower {ι E : Type*} [DecidableEq ι] [Infinite ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (T : ℓ¹(ι, ℝ) →L[ℝ] E)
    (d : ℝ) (sep : ∀ i j, i ≠ j → d ≤ dist (T (lp.single 1 i 1)) (T (lp.single 1 j 1))) :
    d/2 ≤ infDist T compactSet := by
  classical
  by_contra! bad
  obtain ⟨r, _, lt, C, net⟩ := (essential_error_lt_iff T _).mp bad
  choose c mem close using net
  obtain ⟨i, j, ne, eq⟩ := Finite.exists_ne_map_eq_of_infinite (fun i ↦ (⟨c i, mem i⟩ : C))
  have e : c i = c j := congrArg Subtype.val eq
  have v := dist_triangle_right (T (lp.single 1 i 1)) (T (lp.single 1 j 1)) (c i)
  rw [e] at v; linarith [sep i j ne, e ▸ close i, close j]

private lemma sharp_lower : 1/2 ≤ infDist inclusion compactSet := by
  apply separated_lower inclusion 1; intro i j h
  have v := lp.norm_apply_le_norm ENNReal.top_ne_zero (col i - col j) i
  rw [dist_eq_norm]; change 1 ≤ ‖col i - col j‖
  change ‖col i i - col j i‖ ≤ _ at v; simpa [col_val, h] using v

-- The constant half is not a column, but lies within one half of every column.
example : (∀ i, dist (col i) half ≤ 1/2) ∧ ∀ i, half ≠ col i := by
  refine ⟨radius, fun i e ↦ ?_⟩; have at_i := congrArg (fun f : B ↦ f i) e
  change (1/2 : ℝ) = col i i at at_i; norm_num [col_val] at at_i

-- The finite-rank criterion gives a rank-one approximation at the closed tolerance.
example : ∃ S : A →L[ℝ] B, FiniteDimensional ℝ (LinearMap.range S.toLinearMap) ∧
    Module.finrank ℝ (LinearMap.range S.toLinearMap) ≤ 1 ∧ ‖inclusion - S‖ ≤ 1/2 := by
  apply (rank_budget_iff inclusion 1 (by norm_num)).mpr
  refine ⟨Submodule.span ℝ {half}, Module.Finite.span_of_finite ℝ (finite_singleton _), ?_, ?_⟩
  · simpa using (finrank_span_le_ncard (R := ℝ) {half} (finite_singleton _))
  · intro i; exact (infDist_le_dist_of_mem (Submodule.subset_span (mem_singleton half))).trans
      (radius i)

-- No compact operator improves that error. Equality is feasible, not just an infimum.
example (r : ℝ) (hr : 0 ≤ r) : (∃ S : A →L[ℝ] B, IsCompactOperator S ∧ ‖inclusion - S‖ ≤ r) ↔
    1/2 ≤ r := by
  constructor
  · rintro ⟨S, hS, err⟩
    exact sharp_lower.trans ((infDist_le_dist_of_mem (s := compactSet) hS).trans
      (by simpa only [dist_eq_norm] using err))
  · intro h; apply (compact_budget_iff inclusion hr).mpr
    refine ⟨{half}, isCompact_singleton, ⟨half, rfl⟩, fun i ↦ ?_⟩
    rw [infDist_singleton]; exact (radius i).trans h

-- Zero rank costs one, not one half. Explicitly requiring finite dimension excludes
-- the natural-number finrank convention for an infinite-dimensional range.
example (r : ℝ) (hr : 0 ≤ r) : (∃ S : A →L[ℝ] B,
    FiniteDimensional ℝ (LinearMap.range S.toLinearMap) ∧
    Module.finrank ℝ (LinearMap.range S.toLinearMap) ≤ 0 ∧ ‖inclusion - S‖ ≤ r) ↔ 1 ≤ r := by
  rw [rank_budget_iff inclusion 0 hr]
  have one i : ‖col i‖ = 1 := by
    change ‖(lp.single ∞ i (1 : ℝ) : B)‖ = 1; simp [lp.norm_single (by simp : (0 : ℝ≥0∞) < ∞)]
  have bot : ((⊥ : Submodule ℝ B) : Set B) = {0} := by ext; simp
  constructor
  · rintro ⟨W, fin, dim, close⟩; let _ := fin
    rw [Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero dim), bot] at close
    simpa only [infDist_singleton, dist_zero_right, one] using close 0
  · intro h; refine ⟨⊥, inferInstance, by simp, fun i ↦ ?_⟩
    rw [bot, infDist_singleton, dist_zero_right]; exact (one i).le.trans h

-- In the ℓ¹ norm the same coordinate vectors are two apart. Even compact maps then cost one.
example : infDist (ContinuousLinearMap.id ℝ A) compactSet = 1 := by
  let T := ContinuousLinearMap.id ℝ A
  have lo : (2 : ℝ)/2 ≤ infDist T compactSet := by
    apply separated_lower T 2; intro i j hij
    let x : A := lp.single 1 i 1 - lp.single 1 j 1
    have h : HasSum (fun k ↦ ‖x k‖) ‖x‖ := by simpa using lp.hasSum_norm (p := 1) (by simp) x
    have v := h.summable.sum_le_tsum ({i,j} : Finset ℝ) (fun k _ ↦ norm_nonneg _)
    rw [h.tsum_eq] at v
    have ei : x i = 1 := by
      change (lp.single 1 i (1 : ℝ) : A) i - (lp.single 1 j 1 : A) i = _; simp [hij]
    have ej : x j = -1 := by
      change (lp.single 1 i (1 : ℝ) : A) j - (lp.single 1 j 1 : A) j = _; simp [hij.symm]
    change 2 ≤ dist (lp.single 1 i (1 : ℝ) : A) (lp.single 1 j 1)
    rw [dist_eq_norm]; change 2 ≤ ‖x‖; norm_num [Finset.sum_insert, hij, ei, ej] at v; exact v
  apply le_antisymm _ (by simpa using lo)
  have z : (0 : A →L[ℝ] A) ∈ compactSet := isCompactOperator_zero
  have ub := infDist_le_dist_of_mem (x := T) z
  rw [dist_zero_right] at ub
  exact ub.trans (T.opNorm_le_bound zero_le_one fun x ↦ by simp [T])

-- Lebl, Basic Analysis I, v6.3, §6.1, Exercise 6.1.10, p. 233. Spikes at the distinct
-- points 1/(n+1) vanish pointwise but not uniformly on [0,1]. As columns of the inclusion,
-- they also distinguish the sharp compact and rank-zero approximation costs above.
example : ∃ z : ℕ → ℝ, Function.Injective z ∧ (∀ n, z n ∈ Icc (0 : ℝ) 1 ∧ col (z n) (z n) = 1) ∧
    (∀ x ∈ Icc (0 : ℝ) 1, Tendsto (fun n ↦ col (z n) x) atTop (𝓝 0)) ∧
    ¬ TendstoUniformlyOn (fun n x ↦ col (z n) x) 0 atTop (Icc 0 1) ∧
    infDist inclusion compactSet = 1/2 := by
  let z (n : ℕ) : ℝ := 1/(n+1)
  have anti : StrictAnti z := strictAnti_nat_of_succ_lt fun n ↦ by
    apply one_div_lt_one_div_of_lt (by positivity); push_cast; linarith
  have mem n : z n ∈ Icc (0 : ℝ) 1 := by
    dsimp [z]; constructor; · positivity
    apply (div_le_one (by positivity)).mpr; linarith [Nat.cast_nonneg (α := ℝ) n]
  refine ⟨z, anti.injective, fun n ↦ ⟨mem _, by simp [col_val]⟩, ?_, ?_, ?_⟩
  · intro x _; apply tendsto_const_nhds.congr'
    by_cases ex : ∃ n, x = z n
    · obtain ⟨k, rfl⟩ := ex
      filter_upwards [eventually_gt_atTop k] with n hn; simp [col_val, (anti hn).ne']
    · filter_upwards with n; have ne : x ≠ z n := fun h ↦ ex ⟨n,h⟩; simp [col_val,ne]
  · intro h; obtain ⟨n, bad⟩ := (Metric.tendstoUniformlyOn_iff.mp h 1 zero_lt_one).exists
    have q := bad _ (mem n); norm_num [col_val, Real.dist_eq] at q
  · apply le_antisymm _ sharp_lower
    by_contra! lt
    have bad : infDist inclusion compactSet < infDist inclusion compactSet :=
      (essential_error_lt_iff inclusion (infDist inclusion compactSet)).mpr
      ⟨1/2, by norm_num, lt, {half}, fun i ↦ ⟨half, Finset.mem_singleton_self _, radius i⟩⟩
    exact (lt_irrefl _ bad)

-- Any feasible compact error budget for the inclusion forces a single center b to
-- approximate infinitely many different spikes within r+ε, simultaneously for all ε>0.
example {r : ℝ} (hr : 0 ≤ r) (feasible : ∃ S : A →L[ℝ] B,
    IsCompactOperator S ∧ ‖inclusion - S‖ ≤ r) : ∃ b : B, ∃ φ : ℕ → ℕ, StrictMono φ ∧
    ∀ ε > 0, ∀ᶠ n in atTop, dist (col (φ n)) b < r + ε := by
  obtain ⟨K, hc, ne, bd⟩ := (compact_budget_iff inclusion hr).mp feasible
  choose v hv best using fun n : ℕ ↦ hc.exists_infDist_eq_dist ne (col n)
  obtain ⟨b, _, φ, mono, conv⟩ := hc.tendsto_subseq hv
  refine ⟨b, φ, mono, fun ε he ↦ ?_⟩
  filter_upwards [Metric.tendsto_nhds.mp conv ε he] with n hn
  exact (dist_triangle _ (v (φ n)) _).trans_lt
    (add_lt_add_of_le_of_lt ((best (φ n)) ▸ bd (φ n)) hn)

end

end ColumnApproximationTest
