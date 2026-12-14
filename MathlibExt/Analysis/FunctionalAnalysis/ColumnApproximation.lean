/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Analysis.Normed.Operator.Compact.FiniteDimension
public import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Approximating operators on real ℓ¹ by approximating their columns

For an operator on an absolutely summable family of real coefficients, each column is the
image of a coordinate unit vector. Rank-constrained approximation reduces to distances of
these columns from a common finite-dimensional subspace. For a Banach target, allowing a
compact operator instead amounts to measuring distances from a common compact set. Both
criteria retain the specified error, without enlarging a closed tolerance.
-/

public section
noncomputable section

open Set Metric Filter
open scoped lp ENNReal Topology

namespace MathlibExt.ColumnApproximation

variable {ι E : Type*} [DecidableEq ι] [NormedAddCommGroup E] [NormedSpace ℝ E]

private abbrev unit (i : ι) : ℓ¹(ι, ℝ) := lp.single 1 i 1
private lemma unit_norm (i : ι) : ‖unit i‖ = 1 := by simp [unit, lp.norm_single zero_lt_one]

omit [DecidableEq ι] in
private lemma terms (x : ℓ¹(ι, ℝ)) : HasSum (fun i ↦ ‖x i‖) ‖x‖ := by
  simpa using lp.hasSum_norm (p := 1) (by simp) x

private lemma columns_sum (T : ℓ¹(ι, ℝ) →L[ℝ] E) (x : ℓ¹(ι, ℝ)) :
    HasSum (fun i ↦ x i • T (unit i)) (T x) := by
  have h := (lp.hasSum_single (p := 1) (by simp) x).mapL T
  apply h.congr_fun; intro i
  rw [← map_smul, unit, ← lp.single_smul]; simp

private lemma column_bound (T : ℓ¹(ι, ℝ) →L[ℝ] E) (i : ι) : ‖T (unit i)‖ ≤ ‖T‖ := by
  simpa [unit_norm] using T.le_opNorm (unit i)

private lemma norm_test (T : ℓ¹(ι, ℝ) →L[ℝ] E) {r : ℝ} (hr : 0 ≤ r) :
    ‖T‖ ≤ r ↔ ∀ i, ‖T (unit i)‖ ≤ r := by
  refine ⟨fun h i ↦ (column_bound T i).trans h, fun h ↦ T.opNorm_le_bound hr fun x ↦ ?_⟩
  apply (columns_sum T x).norm_le_of_bounded ((terms x).mul_left r)
  intro i; rw [norm_smul, mul_comm r]; gcongr; exact h i

private lemma error_test (T S : ℓ¹(ι, ℝ) →L[ℝ] E) {r : ℝ} (hr : 0 ≤ r) :
    ‖T - S‖ ≤ r ↔ ∀ i, dist (T (unit i)) (S (unit i)) ≤ r := by
  simpa only [dist_eq_norm, sub_apply] using norm_test (T - S) hr

private lemma synth [CompleteSpace E] (v : ι → E) (C : ℝ) (bnd : ∀ i, ‖v i‖ ≤ C) :
    ∃ S : ℓ¹(ι, ℝ) →L[ℝ] E, ∀ i, S (unit i) = v i := by
  have bound (x : ℓ¹(ι, ℝ)) (i : ι) : ‖x i • v i‖ ≤ C * ‖x i‖ := by
    rw [norm_smul, mul_comm C]; gcongr; exact bnd i
  have summ (x : ℓ¹(ι, ℝ)) : Summable fun i ↦ x i • v i :=
    ((terms x).summable.mul_left C).of_norm_bounded (bound x)
  let M : ℓ¹(ι, ℝ) →ₗ[ℝ] E :=
    { toFun := fun x ↦ ∑' i, x i • v i
      map_add' := by
        intro x y; rw [← (summ x).tsum_add (summ y)]; apply tsum_congr; intro i
        change (x i + y i) • v i = _; rw [add_smul]
      map_smul' := by
        intro a x; rw [← (summ x).tsum_const_smul]; apply tsum_congr; intro i
        change (a * x i) • v i = a • x i • v i; rw [mul_smul] }
  let S := M.mkContinuous C fun x ↦ (summ x).hasSum.norm_le_of_bounded ((terms x).mul_left C)
    (bound x)
  refine ⟨S, fun i ↦ ?_⟩
  change ∑' j, unit i j • v j = v i
  rw [tsum_eq_single i (fun j hj ↦ by simp [unit, hj])]; simp [unit]

private lemma nearest (W : Submodule ℝ E) [FiniteDimensional ℝ W] (x : E) :
    ∃ w : W, dist x w = infDist x (W : Set E) := by
  let := FiniteDimensional.proper_real W
  let B := closedBall (0 : W) (2 * ‖x‖)
  have z : (0 : W) ∈ B := mem_closedBall_self (by positivity)
  obtain ⟨w, _, best⟩ := (isCompact_closedBall (0 : W) (2 * ‖x‖)).exists_isMinOn ⟨_, z⟩
    (f := fun v : W ↦ dist x (v : E)) (continuous_const.dist continuous_subtype_val).continuousOn
  refine ⟨w, le_antisymm ((le_infDist ⟨0, W.zero_mem⟩).mpr ?_) (infDist_le_dist_of_mem w.property)⟩
  intro y hy; by_cases h : (⟨y, hy⟩ : W) ∈ B
  · exact best h
  · have big : 2 * ‖x‖ < ‖y‖ := lt_of_not_ge fun e ↦ h (mem_closedBall_zero_iff.mpr e)
    have small : dist x (w : E) ≤ ‖x‖ := by simpa using best z
    linarith [dist_triangle y x 0, dist_comm x y, dist_zero_right x, dist_zero_right y]

/-- **Exact approximation on ℓ¹ at a specified finite rank.**
Let $T$ map the real space $\ell^1(I)$ continuously and linearly into a real normed space $E$.
There is an operator of rank at most $k$ within operator-norm error $r\ge0$ exactly when some
subspace of dimension at most $k$ lies within distance $r$ of every column $T e_i$. Both
bounds are inclusive. The target need not be complete and the index set need not be countable.

Source: proved here. -/
theorem rank_budget_iff (T : ℓ¹(ι, ℝ) →L[ℝ] E) (k : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    (∃ S : ℓ¹(ι, ℝ) →L[ℝ] E, FiniteDimensional ℝ (LinearMap.range S.toLinearMap) ∧
      Module.finrank ℝ (LinearMap.range S.toLinearMap) ≤ k ∧ ‖T - S‖ ≤ r) ↔
    ∃ W : Submodule ℝ E, FiniteDimensional ℝ W ∧ Module.finrank ℝ W ≤ k ∧
      ∀ i, infDist (T (lp.single 1 i 1)) (W : Set E) ≤ r := by
  constructor
  · rintro ⟨S, fin, dim, err⟩; refine ⟨_, fin, dim, fun i ↦ ?_⟩
    exact (infDist_le_dist_of_mem (S.toLinearMap.mem_range_self (unit i))).trans
      ((error_test T S hr).mp err i)
  · rintro ⟨W, fin, dim, all⟩; let := fin
    let := FiniteDimensional.completeSpace ℝ W
    choose w hw using fun i ↦ nearest W (T (unit i))
    have close i : dist (T (unit i)) (w i : E) ≤ r := (hw i).trans_le (all i)
    have bound i : ‖w i‖ ≤ r + ‖T‖ := by
      calc ‖w i‖ ≤ dist (T (unit i)) (w i : E) + ‖T (unit i)‖ := by
             simpa [dist_comm] using dist_triangle (w i : E) (T (unit i)) 0
           _ ≤ _ := add_le_add (close i) (column_bound T i)
    obtain ⟨A, hA⟩ := synth w _ bound
    let S := W.subtypeL.comp A
    have le : LinearMap.range S.toLinearMap ≤ W := by rintro _ ⟨x, rfl⟩; exact (A x).property
    refine ⟨S, Submodule.finiteDimensional_of_le le, (Submodule.finrank_mono le).trans dim,
      (error_test T S hr).mpr fun i ↦ ?_⟩
    change dist (T (unit i)) (A (unit i) : E) ≤ r; rw [hA]; exact close i

omit [DecidableEq ι] in
private lemma compact_of_finite_range (T : ℓ¹(ι, ℝ) →L[ℝ] E)
    [FiniteDimensional ℝ (LinearMap.range T.toLinearMap)] : IsCompactOperator T := by
  let W := LinearMap.range T.toLinearMap
  let A := T.codRestrict W T.toLinearMap.mem_range_self
  have h := (isCompactOperator_id_iff_finiteDimensional (𝕜 := ℝ) (E := W)).mpr inferInstance
  exact (h.comp_clm A).clm_comp W.subtypeL

private lemma compact_from_columns [CompleteSpace E] (T : ℓ¹(ι, ℝ) →L[ℝ] E)
    {K : Set E} (hc : IsCompact K) (hk : ∀ i, T (unit i) ∈ K) : IsCompactOperator T := by
  have closed := isClosed_setOfPred_isCompactOperator (𝕜₁ := ℝ) (𝕜₂ := ℝ)
    (σ₁₂ := RingHom.id ℝ) (M₁ := ℓ¹(ι, ℝ)) (M₂ := E)
  change T ∈ {S : ℓ¹(ι, ℝ) →L[ℝ] E | IsCompactOperator S}; rw [← closed.closure_eq]
  apply Metric.mem_closure_iff.mpr; intro ε he
  obtain ⟨C, fin, net⟩ := Metric.totallyBounded_iff.mp hc.totallyBounded (ε/2) (by positivity)
  let W := Submodule.span ℝ C
  let : FiniteDimensional ℝ W := Module.Finite.span_of_finite ℝ fin
  obtain ⟨S, small, _, err⟩ :=
    (rank_budget_iff T (Module.finrank ℝ W) (by positivity : 0 ≤ ε/2)).mpr
    ⟨W, inferInstance, le_rfl, fun i ↦ by
      obtain ⟨c, hc, hit⟩ := mem_iUnion₂.mp (net (hk i))
      exact (infDist_le_dist_of_mem (Submodule.subset_span hc)).trans (mem_ball.mp hit).le⟩
  let := small
  exact ⟨S, compact_of_finite_range S, by rw [dist_eq_norm]; linarith⟩

/-- **Compact approximation at a closed tolerance is detected on the columns of ℓ¹.**
Let $T:\ell^1(I)\to E$ be continuous and real-linear, with $E$ a real Banach space, and let
$r\ge0$. There exists a compact linear operator $S$ with $\|T-S\|\le r$ exactly when there is
a nonempty compact set $K\subseteq E$ at distance at most $r$ from every column $T e_i$.
The condition asks for a single compact set at the stated bound.

Source: proved here. -/
theorem compact_budget_iff [CompleteSpace E] (T : ℓ¹(ι, ℝ) →L[ℝ] E) {r : ℝ} (hr : 0 ≤ r) :
    (∃ S : ℓ¹(ι, ℝ) →L[ℝ] E, IsCompactOperator S ∧ ‖T - S‖ ≤ r) ↔
    ∃ K : Set E, IsCompact K ∧ K.Nonempty ∧ ∀ i, infDist (T (lp.single 1 i 1)) K ≤ r := by
  constructor
  · rintro ⟨S, hS, err⟩
    obtain ⟨K, hK, sub⟩ :=
      IsCompactOperator.image_closedBall_subset_compact (f := S.toLinearMap) hS 1
    have z : (0 : ℓ¹(ι, ℝ)) ∈ closedBall 0 1 := mem_closedBall_self zero_le_one
    refine ⟨K, hK, ⟨_, sub (mem_image_of_mem _ z)⟩, fun i ↦ ?_⟩
    have mem : S (unit i) ∈ K :=
      sub (mem_image_of_mem _ (mem_closedBall_zero_iff.mpr (unit_norm i).le))
    exact (infDist_le_dist_of_mem mem).trans ((error_test T S hr).mp err i)
  · rintro ⟨K, hK, ne, all⟩
    choose v hv eq using fun i ↦ hK.exists_infDist_eq_dist ne (T (unit i))
    obtain ⟨C, bnd⟩ := hK.isBounded.exists_norm_le
    obtain ⟨S, hS⟩ := synth v C (fun i ↦ bnd _ (hv i))
    refine ⟨S, compact_from_columns S hK (fun i ↦ hS i ▸ hv i), (error_test T S hr).mpr fun i ↦ ?_⟩
    change dist (T (unit i)) (S (unit i)) ≤ r; rw [hS, ← eq]; exact all i

/-- **The distance to compact operators is the finite-cover radius of the columns.**
Let $T:\ell^1(I)\to E$ be bounded and real-linear with Banach target. Its operator-norm distance
from the compact operators is strictly below $s$ exactly when the columns $T e_i$ all lie in
finitely many closed balls of one common nonnegative radius strictly below $s$. The centers
are arbitrary points of $E$, not necessarily columns. This infimum test does not assert the
existence of a minimizing compact operator.

Source: proved here. -/
theorem essential_error_lt_iff [CompleteSpace E] (T : ℓ¹(ι, ℝ) →L[ℝ] E) (s : ℝ) :
    infDist T {S : ℓ¹(ι, ℝ) →L[ℝ] E | IsCompactOperator S} < s ↔
    ∃ r : ℝ, 0 ≤ r ∧ r < s ∧ ∃ C : Finset E, ∀ i, ∃ c ∈ C, dist (T (lp.single 1 i 1)) c ≤ r := by
  classical
  have ne : {S : ℓ¹(ι, ℝ) →L[ℝ] E | IsCompactOperator S}.Nonempty := ⟨0, isCompactOperator_zero⟩
  rw [infDist_lt_iff ne]; constructor
  · rintro ⟨S, hS, near⟩
    let a := ‖T - S‖
    have less : a < s := by simpa only [dist_eq_norm] using near
    obtain ⟨K, hK, kne, all⟩ := (compact_budget_iff T (norm_nonneg (T - S))).mp ⟨S, hS, le_rfl⟩
    obtain ⟨C, fin, net⟩ := Metric.totallyBounded_iff.mp hK.totallyBounded ((s-a)/2) (by linarith)
    refine ⟨a + (s-a)/2, by dsimp [a] at *; linarith [norm_nonneg (T-S)], by linarith,
      fin.toFinset, fun i ↦ ?_⟩
    obtain ⟨v, hv, eq⟩ := hK.exists_infDist_eq_dist kne (T (unit i))
    obtain ⟨c, hc, hit⟩ := mem_iUnion₂.mp (net hv)
    refine ⟨c, fin.mem_toFinset.mpr hc, (dist_triangle _ v c).trans ?_⟩
    exact add_le_add (eq ▸ all i) (mem_ball.mp hit).le
  · rintro ⟨r, hr, lt, C, cover⟩
    let K : Set E := insert 0 (C : Set E)
    obtain ⟨S, hS, err⟩ := (compact_budget_iff T hr).mpr
      ⟨K, (C.finite_toSet.insert _).isCompact, ⟨0, mem_insert ..⟩, fun i ↦ by
        obtain ⟨c, mem, d⟩ := cover i
        exact (infDist_le_dist_of_mem (mem_insert_of_mem _ mem)).trans d⟩
    exact ⟨S, hS, by rw [dist_eq_norm]; exact err.trans_lt lt⟩

end MathlibExt.ColumnApproximation
