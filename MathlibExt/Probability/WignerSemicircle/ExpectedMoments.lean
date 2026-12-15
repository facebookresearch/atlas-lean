/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Probability.IdentDistrib
public import MathlibExt.Probability.Distributions.Semicircle
public import MathlibExt.Probability.WignerMatrixReal
public import MathlibExt.Probability.WignerSemicircle.MomentProduct
public import MathlibExt.Probability.WignerSemicircle.WalkBounds
public import MathlibExt.Probability.WignerSemicircle.WalkCatalan

import Mathlib.Analysis.SpecificLimits.Basic
import MathlibExt.LinearAlgebra.Matrix.TracePowClosedWalks

/-!
# Expected moments of Wigner matrices

For an array `X i j` (`i, j ∈ ℕ`) of measurable random variables bounded by a constant, whose
entries `X i j`, `i ≤ j`, are independent, identically distributed, centred and of variance `1`,
the expected `k`-th moment `𝔼 [n⁻¹ tr (W_n / √n)^k]` of the empirical
spectral measure converges, for every `k ≥ 1`, to the `k`-th moment of the semicircle law
(Anderson, Guionnet and Zeitouni, *An Introduction to Random Matrices*, Lemma 2.1.6; Tao, *Topics
in Random Matrix Theory*, §2.3.4). The same holds, for every `k`, for the normalised real Wigner
matrix `X_N` of an array whose entries `Z i j`, `i ≤ j`, are independent, centred and of finite
moments of every order, with the off-diagonal entries identically distributed of variance `1` and
the diagonal entries identically distributed (Lemma 2.1.6 as the source states it, under its
assumptions (2.1.1)).

The expectation is `n^{-1-k/2} ∑_w 𝔼 [∏_t X (e_t)]` over the closed walks `w` of length `k` on
`{0, …, n - 1}`. A walk with an edge traversed once contributes `0`; a walk that traverses each of
its edges at least twice and visits `k / 2 + 1` vertices traverses each edge exactly twice, none
of them a loop `{i, i}`, and contributes `1`, and these walks are counted by
`C_{k/2} n (n - 1) ⋯ (n - k/2)`; the remaining walks visit at most `(k + 1) / 2` vertices, so they
number `O(n^{(k+1)/2})`, and as the contribution of each walk is bounded uniformly, their total
contribution vanishes in the limit.
-/

@[expose] public section

namespace MathlibExt.Probability.WignerSemicircle

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology

namespace ExpectedMoments

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The closed walks of the leading term: those that traverse each of their edges at least twice
and visit `k / 2 + 1` vertices. -/
private abbrev IsLeading {k n : ℕ} (w : Fin k → Fin n) : Prop :=
  (∀ p ∈ walkEdges (fun t => (w t : ℕ)), 2 ≤ edgeMult (fun t => (w t : ℕ)) p) ∧
    2 * (walkVertices (fun t => (w t : ℕ))).card = k + 2

omit [MeasurableSpace Ω] in
private lemma norm_prod_le (X : ℕ → ℕ → Ω → ℝ) {B : ℝ} (hbdd : ∀ i j ω, |X i j ω| ≤ B) {k : ℕ}
    (w : Fin k → ℕ) (ω : Ω) :
    ‖∏ t, X (walkEdge w t).1 (walkEdge w t).2 ω‖ ≤ B ^ k := by
  rw [Real.norm_eq_abs, Finset.abs_prod]
  calc ∏ t, |X (walkEdge w t).1 (walkEdge w t).2 ω| ≤ ∏ _t : Fin k, B :=
        Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun _ _ => hbdd _ _ _)
    _ = B ^ k := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

private lemma integrable_prod (μ : Measure Ω) [IsProbabilityMeasure μ] (X : ℕ → ℕ → Ω → ℝ)
    (hmeas : ∀ i j, Measurable (X i j)) {B : ℝ} (hbdd : ∀ i j ω, |X i j ω| ≤ B) {k : ℕ}
    (w : Fin k → ℕ) :
    Integrable (fun ω => ∏ t, X (walkEdge w t).1 (walkEdge w t).2 ω) μ :=
  Integrable.of_bound
    (Finset.measurable_fun_prod (f := fun t ω => X (walkEdge w t).1 (walkEdge w t).2 ω) univ
      fun _ _ => hmeas _ _).aestronglyMeasurable
    (B ^ k) (Eventually.of_forall (norm_prod_le X hbdd w))

private lemma abs_integral_prod_le (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ℕ → ℕ → Ω → ℝ) {B : ℝ} (hbdd : ∀ i j ω, |X i j ω| ≤ B) {k : ℕ} (w : Fin k → ℕ) :
    |∫ ω, ∏ t, X (walkEdge w t).1 (walkEdge w t).2 ω ∂μ| ≤ B ^ k := by
  have h := norm_integral_le_of_norm_le_const (μ := μ)
    (Eventually.of_forall (norm_prod_le X hbdd w))
  rwa [Real.norm_eq_abs, probReal_univ, mul_one] at h

private lemma integral_eq_prod (μ : Measure Ω) (X : ℕ → ℕ → Ω → ℝ)
    (hmeas : ∀ i j, Measurable (X i j))
    (hindep : iIndepFun (fun ij : {p : ℕ × ℕ // p.1 ≤ p.2} => X ij.val.1 ij.val.2) μ)
    {k : ℕ} (w : Fin k → ℕ) :
    ∫ ω, ∏ t, X (walkEdge w t).1 (walkEdge w t).2 ω ∂μ =
      ∏ p ∈ walkEdges w, ∫ ω, X p.1 p.2 ω ^ edgeMult w p ∂μ :=
  integral_prod_eq_prod_integral_pow μ X hmeas hindep (walkEdge w) (walkEdge_fst_le_snd w)

private lemma one_le_edgeMult {k : ℕ} {w : Fin k → ℕ} {p : ℕ × ℕ} (hp : p ∈ walkEdges w) :
    1 ≤ edgeMult w p := by
  unfold walkEdges at hp
  obtain ⟨t, -, rfl⟩ := Finset.mem_image.1 hp
  unfold edgeMult
  exact Nat.succ_le_of_lt (Finset.card_pos.2 ⟨t, Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩⟩)

/-- A closed walk with an edge traversed only once contributes `0`, for centred entries. -/
private lemma integral_prod_eq_zero (μ : Measure Ω) (X : ℕ → ℕ → Ω → ℝ)
    (hmeas : ∀ i j, Measurable (X i j))
    (hindep : iIndepFun (fun ij : {p : ℕ × ℕ // p.1 ≤ p.2} => X ij.val.1 ij.val.2) μ)
    (hmean : ∀ i j, i ≤ j → ∫ ω, X i j ω ∂μ = 0) {k : ℕ} {w : Fin k → ℕ}
    (hw : ¬ ∀ p ∈ walkEdges w, 2 ≤ edgeMult w p) :
    ∫ ω, ∏ t, X (walkEdge w t).1 (walkEdge w t).2 ω ∂μ = 0 := by
  push Not at hw
  obtain ⟨p, hp, hlt⟩ := hw
  have h1 : edgeMult w p = 1 := by
    have := one_le_edgeMult hp
    omega
  rw [integral_eq_prod μ X hmeas hindep w]
  refine Finset.prod_eq_zero hp ?_
  rw [h1]
  simp only [pow_one]
  obtain ⟨t, -, rfl⟩ := Finset.mem_image.1 hp
  exact hmean _ _ (walkEdge_fst_le_snd w t)

/-- A leading closed walk contributes `1` when the entries along its edges have variance `1`: it
traverses each of its edges exactly twice. -/
private lemma integral_prod_eq_one (μ : Measure Ω) (X : ℕ → ℕ → Ω → ℝ)
    (hmeas : ∀ i j, Measurable (X i j))
    (hindep : iIndepFun (fun ij : {p : ℕ × ℕ // p.1 ≤ p.2} => X ij.val.1 ij.val.2) μ)
    {k : ℕ} {w : Fin k → ℕ} (hvar : ∀ p ∈ walkEdges w, ∫ ω, X p.1 p.2 ω ^ 2 ∂μ = 1)
    (hA : ∀ p ∈ walkEdges w, 2 ≤ edgeMult w p) (hv : 2 * (walkVertices w).card = k + 2) :
    ∫ ω, ∏ t, X (walkEdge w t).1 (walkEdge w t).2 ω ∂μ = 1 := by
  rw [integral_eq_prod μ X hmeas hindep w]
  refine Finset.prod_eq_one fun p hp => ?_
  rw [edgeMult_eq_two_of_two_mul_card_walkVertices_eq w hA hv p hp]
  exact hvar p hp

private lemma card_walkVertices_coe {k n : ℕ} (w : Fin k → Fin n) :
    (walkVertices fun t => (w t : ℕ)).card = (univ.image w).card := by
  unfold walkVertices
  have h : (univ.image fun t => (w t : ℕ)) = (univ.image w).image Fin.val := by
    rw [Finset.image_image]
    rfl
  rw [h]
  exact Finset.card_image_of_injective _ Fin.val_injective

/-- The walks that are not leading contribute at most `(n + 1)^v v^k C` with `v = (k + 1) / 2`,
when each walk contributes at most `C` in absolute value and a walk with an edge traversed once
contributes `0`. -/
private lemma abs_sum_rest_le {n k : ℕ} (E : (Fin k → Fin n) → ℝ) {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ w, |E w| ≤ C)
    (hzero : ∀ w : Fin k → Fin n,
      ¬ (∀ p ∈ walkEdges (fun t => (w t : ℕ)), 2 ≤ edgeMult (fun t => (w t : ℕ)) p) → E w = 0) :
    |∑ w ∈ univ.filter (fun w : Fin k → Fin n => ¬ IsLeading w), E w| ≤
      (((n + 1) ^ ((k + 1) / 2) * ((k + 1) / 2) ^ k : ℕ) : ℝ) * C := by
  calc _ ≤ ∑ w ∈ univ.filter (fun w : Fin k → Fin n => ¬ IsLeading w), |E w| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ w ∈ univ.filter (fun w : Fin k → Fin n => ¬ IsLeading w),
          if (univ.image w).card ≤ (k + 1) / 2 then C else 0 := by
        refine Finset.sum_le_sum fun w hw => ?_
        have hw' := (Finset.mem_filter.1 hw).2
        by_cases hA : ∀ p ∈ walkEdges (fun s => (w s : ℕ)), 2 ≤ edgeMult (fun s => (w s : ℕ)) p
        · have h2 := two_mul_card_walkVertices_le _ hA
          have h3 : 2 * (walkVertices fun s => (w s : ℕ)).card ≠ k + 2 := fun h => hw' ⟨hA, h⟩
          rw [card_walkVertices_coe] at h2 h3
          split_ifs with hc
          · exact hC w
          · exact (hc (by omega)).elim
        · rw [hzero w hA, abs_zero]
          split_ifs
          · exact hC0
          · exact le_rfl
    _ ≤ ∑ w : Fin k → Fin n, if (univ.image w).card ≤ (k + 1) / 2 then C else 0 := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun w _ _ => ?_
        split_ifs
        · exact hC0
        · exact le_rfl
    _ = ((univ.filter fun w : Fin k → Fin n => (univ.image w).card ≤ (k + 1) / 2).card : ℝ) *
          C := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right
          (Nat.cast_le.2 (card_filter_card_image_le k n ((k + 1) / 2))) hC0

private lemma tendsto_descFactorial_div (m : ℕ) :
    Tendsto (fun n : ℕ => (n.descFactorial (m + 1) : ℝ) / (n : ℝ) ^ (m + 1)) atTop (𝓝 1) := by
  have hlow : Tendsto (fun n : ℕ => (1 - (m : ℝ) / n) ^ (m + 1)) atTop (𝓝 1) := by
    have h := ((tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1)).sub
      (tendsto_const_div_atTop_nhds_zero_nat (m : ℝ))).pow (m + 1)
    rwa [sub_zero, one_pow] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop (m + 1)] with n hn
    have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
    have h1 : ((n : ℝ) - m) ^ (m + 1) ≤ n.descFactorial (m + 1) := by
      have h2 := Nat.pow_sub_le_descFactorial n (m + 1)
      rw [show n + 1 - (m + 1) = n - m by omega] at h2
      have h3 : ((n - m : ℕ) : ℝ) = (n : ℝ) - m := Nat.cast_sub (by omega)
      rw [← h3]
      exact_mod_cast h2
    rw [one_sub_div hn0.ne', div_pow]
    exact div_le_div_of_nonneg_right h1 (by positivity)
  · filter_upwards with n
    exact div_le_one_of_le₀ (by exact_mod_cast Nat.descFactorial_le_pow n (m + 1))
      (by positivity)

private lemma tendsto_pow_succ_div_pow (a : ℕ) :
    Tendsto (fun n : ℕ => ((n : ℝ) + 1) ^ a / (n : ℝ) ^ a) atTop (𝓝 1) := by
  have h1 : Tendsto (fun n : ℕ => ((n : ℝ) + 1) / n) atTop (𝓝 1) := by
    have h := (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1)).add
      (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
    rw [add_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    rw [add_div, div_self hn0]
  have h := h1.pow a
  rw [one_pow] at h
  exact h.congr fun n => div_pow _ _ _

/-- The leading term converges to the Catalan number. -/
private lemma tendsto_main (m : ℕ) :
    Tendsto (fun n : ℕ => ((n : ℝ) * Real.sqrt n ^ (2 * m))⁻¹ *
      ((catalan m * n.descFactorial (m + 1) : ℕ) : ℝ)) atTop (𝓝 (catalan m : ℝ)) := by
  have h := (tendsto_descFactorial_div m).const_mul (catalan m : ℝ)
  rw [mul_one] at h
  refine h.congr fun n => ?_
  rw [pow_mul, Real.sq_sqrt (Nat.cast_nonneg _)]
  push_cast
  ring

/-- The normalization times the bound on the number of remaining walks tends to `0`. -/
private lemma tendsto_rest (k : ℕ) :
    Tendsto (fun n : ℕ => ((n : ℝ) * Real.sqrt n ^ k)⁻¹ * ((n : ℝ) + 1) ^ ((k + 1) / 2)) atTop
      (𝓝 0) := by
  obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' k
  · rw [show (2 * m + 1) / 2 = m by omega]
    have h := (tendsto_pow_succ_div_pow m).mul (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
    rw [mul_zero] at h
    refine h.congr fun n => ?_
    rw [pow_mul, Real.sq_sqrt (Nat.cast_nonneg _)]
    ring
  · rw [show (2 * m + 1 + 1) / 2 = m + 1 by omega]
    have h := (tendsto_pow_succ_div_pow (m + 1)).mul
      (tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop))
    rw [mul_zero] at h
    refine h.congr fun n => ?_
    simp only [Function.comp_apply]
    rw [pow_succ (Real.sqrt (n : ℝ)) (2 * m), pow_mul, Real.sq_sqrt (Nat.cast_nonneg _)]
    ring

/-- Let `E n w` be numbers indexed by the closed walks `w : Fin k → Fin n`, with `k ≥ 1`, bounded
in absolute value by `C`, equal to `0` when `w` traverses some edge only once and to `1` when `w`
is leading. Then `(n (√n)^k)⁻¹ ∑_w E n w → ∫ xᵏ dσ` as `n → ∞`. -/
private lemma tendsto_inv_mul_sum {k : ℕ} (hk : 0 < k) (E : ∀ n : ℕ, (Fin k → Fin n) → ℝ)
    {C : ℝ} (hC : ∀ n w, |E n w| ≤ C)
    (hzero : ∀ n (w : Fin k → Fin n),
      ¬ (∀ p ∈ walkEdges (fun t => (w t : ℕ)), 2 ≤ edgeMult (fun t => (w t : ℕ)) p) →
        E n w = 0)
    (hone : ∀ n (w : Fin k → Fin n), IsLeading w → E n w = 1) :
    Tendsto (fun n : ℕ => ((n : ℝ) * Real.sqrt n ^ k)⁻¹ * ∑ w : Fin k → Fin n, E n w) atTop
      (𝓝 (∫ x, x ^ k ∂semicircleReal)) := by
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 1 fun _ => 0)
  have hsplit : ∀ n, ∑ w : Fin k → Fin n, E n w =
      ((univ.filter fun w : Fin k → Fin n => IsLeading w).card : ℝ) +
        ∑ w ∈ univ.filter (fun w : Fin k → Fin n => ¬ IsLeading w), E n w := fun n => by
    rw [← Finset.sum_filter_add_sum_filter_not univ (fun w : Fin k → Fin n => IsLeading w),
      Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one]
    congr 1
    exact Finset.sum_congr rfl fun w hw => hone n w (Finset.mem_filter.1 hw).2
  simp_rw [hsplit, mul_add]
  rw [← add_zero (∫ x, x ^ k ∂semicircleReal)]
  refine Tendsto.add ?_ ?_
  · obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' k
    · have hm : 0 < m := by omega
      rw [integral_pow_two_mul_semicircleReal]
      have hcard : ∀ n, (univ.filter fun w : Fin (2 * m) → Fin n => IsLeading w).card =
          catalan m * n.descFactorial (m + 1) := fun n => by
        rw [← card_filter_treeWalks hm n]
        congr 1
        exact Finset.filter_congr fun w _ => and_congr_right fun _ =>
          ⟨fun h => by omega, fun h => by omega⟩
      simp_rw [hcard]
      exact tendsto_main m
    · rw [integral_pow_two_mul_add_one_semicircleReal]
      have hcard : ∀ n, (univ.filter fun w : Fin (2 * m + 1) → Fin n => IsLeading w).card = 0 :=
        fun n => by
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro w _ h
          have := h.2
          omega
      simp only [hcard, Nat.cast_zero, mul_zero]
      exact tendsto_const_nhds
  · refine squeeze_zero_norm (a := fun n : ℕ => ((n : ℝ) * Real.sqrt n ^ k)⁻¹ *
        ((n : ℝ) + 1) ^ ((k + 1) / 2) * ((((k + 1) / 2 : ℕ) : ℝ) ^ k * C))
      (fun n => ?_) ?_
    · have hc : 0 ≤ ((n : ℝ) * Real.sqrt n ^ k)⁻¹ := by positivity
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hc]
      calc _ ≤ ((n : ℝ) * Real.sqrt n ^ k)⁻¹ *
            ((((n + 1) ^ ((k + 1) / 2) * ((k + 1) / 2) ^ k : ℕ) : ℝ) * C) :=
            mul_le_mul_of_nonneg_left (abs_sum_rest_le (E n) hC0 (hC n) (hzero n)) hc
        _ = _ := by push_cast; ring
    · have h := (tendsto_rest k).mul_const ((((k + 1) / 2 : ℕ) : ℝ) ^ k * C)
      rwa [zero_mul] at h

/-! ### Entries with finite moments -/

/-- `|∏_t a_t| ≤ ∑_t |a_t|ᵏ` for `a : Fin k → ℝ` with `k ≥ 1`. -/
private lemma abs_prod_le_sum_abs_pow {k : ℕ} (hk : 0 < k) (a : Fin k → ℝ) :
    |∏ t, a t| ≤ ∑ t, |a t| ^ k := by
  obtain ⟨t₀, -, ht₀⟩ := Finset.exists_max_image univ (fun t => |a t|) ⟨⟨0, hk⟩, mem_univ _⟩
  rw [Finset.abs_prod]
  calc ∏ t, |a t| ≤ ∏ _t : Fin k, |a t₀| :=
        Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun t _ => ht₀ t (mem_univ t)
    _ = |a t₀| ^ k := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    _ ≤ ∑ t, |a t| ^ k :=
        Finset.single_le_sum (f := fun t => |a t| ^ k) (fun _ _ => by positivity) (mem_univ t₀)

/-- If `|X i j|ᵏ` is integrable for `i ≤ j`, the product of the entries along a closed walk of
length `k ≥ 1` is integrable. -/
private lemma integrable_prod_of_integrable_abs_pow (μ : Measure Ω) (X : ℕ → ℕ → Ω → ℝ)
    (hmeas : ∀ i j, Measurable (X i j)) {k : ℕ} (hk : 0 < k)
    (hint : ∀ i j, i ≤ j → Integrable (fun ω => |X i j ω| ^ k) μ) (w : Fin k → ℕ) :
    Integrable (fun ω => ∏ t, X (walkEdge w t).1 (walkEdge w t).2 ω) μ :=
  Integrable.mono' (integrable_finsetSum univ fun t _ => hint _ _ (walkEdge_fst_le_snd w t))
    (Finset.measurable_fun_prod (f := fun t ω => X (walkEdge w t).1 (walkEdge w t).2 ω) univ
      fun _ _ => hmeas _ _).aestronglyMeasurable
    (Eventually.of_forall fun ω => (Real.norm_eq_abs _).trans_le
      (abs_prod_le_sum_abs_pow hk fun t => X (walkEdge w t).1 (walkEdge w t).2 ω))

/-- If `𝔼 |X i j|ᵏ ≤ M` for `i ≤ j`, a closed walk of length `k ≥ 1` contributes at most `k M` in
absolute value. -/
private lemma abs_integral_prod_le_mul (μ : Measure Ω) (X : ℕ → ℕ → Ω → ℝ) {k : ℕ} (hk : 0 < k)
    (hint : ∀ i j, i ≤ j → Integrable (fun ω => |X i j ω| ^ k) μ) {M : ℝ}
    (hM : ∀ i j, i ≤ j → ∫ ω, |X i j ω| ^ k ∂μ ≤ M) (w : Fin k → ℕ) :
    |∫ ω, ∏ t, X (walkEdge w t).1 (walkEdge w t).2 ω ∂μ| ≤ k * M := by
  have h := norm_integral_le_of_norm_le (μ := μ)
    (integrable_finsetSum univ fun t _ => hint _ _ (walkEdge_fst_le_snd w t))
    (Eventually.of_forall fun ω => (Real.norm_eq_abs _).trans_le (abs_prod_le_sum_abs_pow hk
      fun t => X (walkEdge w t).1 (walkEdge w t).2 ω))
  rw [Real.norm_eq_abs, integral_finsetSum univ fun t _ => hint _ _ (walkEdge_fst_le_snd w t)]
    at h
  calc _ ≤ _ := h
    _ ≤ ∑ _t : Fin k, M := Finset.sum_le_sum fun t _ => hM _ _ (walkEdge_fst_le_snd w t)
    _ = k * M := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-! ### Leading walks have no loops -/

/-- The multiplicities of the edges of a closed walk of length `k` add up to `k`. -/
private lemma sum_edgeMult {k : ℕ} (w : Fin k → ℕ) : ∑ p ∈ walkEdges w, edgeMult w p = k := by
  have h := Finset.card_eq_sum_card_fiberwise (s := (univ : Finset (Fin k))) (t := walkEdges w)
    (f := walkEdge w) fun t _ => Finset.mem_image_of_mem _ (mem_univ t)
  rw [Finset.card_univ, Fintype.card_fin] at h
  exact h.symm

/-- A closed walk of positive length visits at most one more vertex than it has edges joining two
different vertices: each vertex other than the first one is first reached along such an edge,
and different vertices along different edges. -/
private lemma card_walkVertices_le_card_filter_add_one {k : ℕ} (w : Fin (k + 1) → ℕ) :
    (walkVertices w).card ≤ ((walkEdges w).filter fun p => p.1 < p.2).card + 1 := by
  classical
  -- `f v` is the first time that `w` visits `v`, and `g v` the time just before it.
  obtain ⟨f, hf⟩ : ∃ f : ℕ → Fin (k + 1), ∀ t, w (f (w t)) = w t ∧ f (w t) ≤ t := by
    refine ⟨fun v => if h : (univ.filter fun t => w t = v).Nonempty then
      (univ.filter fun t => w t = v).min' h else 0, fun t => ?_⟩
    have ht : t ∈ univ.filter fun s => w s = w t := Finset.mem_filter.2 ⟨mem_univ t, rfl⟩
    have hne : (univ.filter fun s => w s = w t).Nonempty := ⟨t, ht⟩
    dsimp only
    rw [dite_eq_left hne]
    exact ⟨(Finset.mem_filter.1 (Finset.min'_mem _ hne)).2, Finset.min'_le _ _ ht⟩
  obtain ⟨g, hg⟩ : ∃ g : ℕ → Fin (k + 1), ∀ v, (g v : ℕ) = f v - 1 :=
    ⟨fun v => ⟨(f v : ℕ) - 1, lt_of_le_of_lt (Nat.sub_le _ _) (f v).isLt⟩, fun _ => rfl⟩
  -- A vertex `v = w t` other than `w 0` is first reached at time `f v > 0`, from `w (g v) ≠ v`.
  have key : ∀ t, w t ≠ w 0 → 0 < (f (w t) : ℕ) ∧
      finRotate (k + 1) (g (w t)) = f (w t) ∧ w (g (w t)) ≠ w t := fun t ht => by
    have h0 : (f (w t) : ℕ) ≠ 0 := fun h0 => ht <| by
      rw [← (hf t).1]
      exact congrArg w (Fin.ext h0)
    have hk := (f (w t)).isLt
    have hgt := hg (w t)
    refine ⟨Nat.pos_of_ne_zero h0, Fin.ext ?_, fun h => ?_⟩
    · rw [coe_finRotate_of_ne_last fun h' => by
        have := congrArg Fin.val h'
        rw [Fin.val_last] at this
        omega]
      omega
    · have h2 : (f (w t) : ℕ) ≤ g (w t) := by
        have := (hf (g (w t))).2
        rw [h] at this
        exact this
      omega
  have hmaps : Set.MapsTo (fun v => walkEdge w (g v)) ((walkVertices w).erase (w 0))
      ((walkEdges w).filter fun p => p.1 < p.2) := fun v hv => by
    obtain ⟨hv0, hvV⟩ := Finset.mem_erase.1 (Finset.mem_coe.1 hv)
    obtain ⟨t, -, rfl⟩ := Finset.mem_image.1 hvV
    obtain ⟨-, hrot, hne⟩ := key t hv0
    refine Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_image_of_mem _ (mem_univ _), ?_⟩)
    simp only [walkEdge, hrot, (hf t).1]
    omega
  have hinj : Set.InjOn (fun v => walkEdge w (g v)) ((walkVertices w).erase (w 0)) := by
    intro u hu v hv huv
    obtain ⟨hu0, huV⟩ := Finset.mem_erase.1 (Finset.mem_coe.1 hu)
    obtain ⟨hv0, hvV⟩ := Finset.mem_erase.1 (Finset.mem_coe.1 hv)
    obtain ⟨s, -, rfl⟩ := Finset.mem_image.1 huV
    obtain ⟨t, -, rfl⟩ := Finset.mem_image.1 hvV
    obtain ⟨hs0, hsrot, -⟩ := key s hu0
    obtain ⟨ht0, htrot, -⟩ := key t hv0
    simp only [walkEdge, hsrot, htrot, (hf s).1, (hf t).1, Prod.mk.injEq] at huv
    obtain ⟨hmin, hmax⟩ := huv
    by_contra hst
    -- Otherwise each of the two vertices is visited just before the other one is first reached.
    have h1 : w (g (w t)) = w s := by omega
    have h2 : w (g (w s)) = w t := by omega
    have h3 : (f (w s) : ℕ) ≤ g (w t) := by
      have := (hf (g (w t))).2
      rw [h1] at this
      exact this
    have h4 : (f (w t) : ℕ) ≤ g (w s) := by
      have := (hf (g (w s))).2
      rw [h2] at this
      exact this
    have := hg (w s)
    have := hg (w t)
    omega
  have h1 := Finset.card_le_card_of_injOn _ hmaps hinj
  have h2 := Finset.pred_card_le_card_erase (s := walkVertices w) (a := w 0)
  omega

/-- A closed walk that traverses each of its edges at least twice and visits `k / 2 + 1` vertices
has no loop: each of its edges joins two different vertices. -/
private lemma fst_lt_snd_of_mem_walkEdges {k : ℕ} {w : Fin k → ℕ}
    (hA : ∀ p ∈ walkEdges w, 2 ≤ edgeMult w p) (hv : 2 * (walkVertices w).card = k + 2)
    {p : ℕ × ℕ} (hp : p ∈ walkEdges w) : p.1 < p.2 := by
  obtain ⟨t, -, -⟩ := Finset.mem_image.1 hp
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by have := t.2; omega⟩
  by_contra hlt
  have h1 := card_walkVertices_le_card_filter_add_one w
  have h2 : ((walkEdges w).filter fun p => p.1 < p.2).card < (walkEdges w).card :=
    Finset.card_lt_card (Finset.filter_ssubset.2 ⟨p, hp, hlt⟩)
  have h3 := Finset.sum_le_sum (f := fun _ => 2) (g := edgeMult w) hA
  rw [sum_edgeMult, Finset.sum_const, smul_eq_mul] at h3
  omega

end ExpectedMoments

open ExpectedMoments in
/-- **Expected moments of a Wigner matrix converge to the semicircle moments.** Let `X i j`
(`i, j ∈ ℕ`) be measurable random variables bounded by `B`, with the entries `X i j`, `i ≤ j`,
independent, identically distributed, of mean `0` and of variance `1`. Then for every `k ≥ 1`,
`𝔼 [traceMoment X n k] → ∫ xᵏ dσ` as `n → ∞`, where `σ` is the semicircle distribution. The proof
does not use that the entries are identically distributed: it needs only their measurability,
independence, bound, means and variances. -/
theorem tendsto_integral_traceMoment {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (X : ℕ → ℕ → Ω → ℝ) (hmeas : ∀ i j, Measurable (X i j))
    (hindep : iIndepFun (fun ij : {p : ℕ × ℕ // p.1 ≤ p.2} => X ij.val.1 ij.val.2) μ)
    (_hident : ∀ i j i' j', i ≤ j → i' ≤ j' → IdentDistrib (X i j) (X i' j') μ μ)
    {B : ℝ} (hbdd : ∀ i j ω, |X i j ω| ≤ B)
    (hmean : ∀ i j, i ≤ j → ∫ ω, X i j ω ∂μ = 0)
    (hvar : ∀ i j, i ≤ j → ∫ ω, X i j ω ^ 2 ∂μ = 1) {k : ℕ} (hk : 0 < k) :
    Tendsto (fun n : ℕ => ∫ ω, traceMoment X n k ω ∂μ) atTop
      (𝓝 (∫ x, x ^ k ∂semicircleReal)) := by
  refine (tendsto_inv_mul_sum hk
      (fun n (w : Fin k → Fin n) => ∫ ω, ∏ t, X (walkEdge (fun s => (w s : ℕ)) t).1
        (walkEdge (fun s => (w s : ℕ)) t).2 ω ∂μ)
      (fun n w => abs_integral_prod_le μ X hbdd _)
      (fun n w hw => integral_prod_eq_zero μ X hmeas hindep hmean hw)
      (fun n w hw => integral_prod_eq_one μ X hmeas hindep
        (fun p hp => by
          obtain ⟨t, -, rfl⟩ := Finset.mem_image.1 hp
          exact hvar _ _ (walkEdge_fst_le_snd _ t))
        hw.1 hw.2)).congr fun n => ?_
  unfold traceMoment
  rw [integral_const_mul, integral_finsetSum _
    fun (w : Fin k → Fin n) _ => integrable_prod μ X hmeas hbdd (fun s => (w s : ℕ))]

end MathlibExt.Probability.WignerSemicircle

namespace MathlibExt.Probability.WignerMatrixMomentsWanted

open MeasureTheory ProbabilityTheory Filter Topology
open MathlibExt.Probability.WignerSemicircle

/-- For `k ≥ 1`, `N⁻¹ tr X_Nᵏ` is the normalized trace moment of the array: the trace of a power
is a sum over closed walks. -/
private lemma inv_mul_trace_wignerMatrixReal_pow {Ω : Type*} (Z : ℕ → ℕ → Ω → ℝ) (N : ℕ)
    {k : ℕ} (hk : 0 < k) (ω : Ω) :
    (N : ℝ)⁻¹ * Matrix.trace (wignerMatrixReal Z N ω ^ k) = traceMoment Z N k ω := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  rw [Matrix.trace_pow_eq_sum_prod_cyclic, traceMoment, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  have h : ∏ j, wignerMatrixReal Z N ω (w j) (w (j + 1)) =
      (∏ t, Z (walkEdge (fun s => (w s : ℕ)) t).1 (walkEdge (fun s => (w s : ℕ)) t).2 ω) /
        Real.sqrt N ^ (m + 1) := by
    simp only [wignerMatrixReal]
    rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    congr 1
    refine Finset.prod_congr rfl fun t _ => ?_
    rw [walkEdge, finRotate_apply]
  rw [h]
  ring

open MathlibExt.Probability.WignerSemicircle.ExpectedMoments in
/-- **Expected moments of a Wigner matrix converge to the semicircle moments** (Anderson, Guionnet
and Zeitouni, *An Introduction to Random Matrices* (manuscript numbering), Lemma 2.1.6). Let the
entries `Z i j`
(`i ≤ j`) be independent, with the off-diagonal entries (`i < j`) identically distributed, the
diagonal entries identically distributed, all centred, the off-diagonal ones of variance `1`, and
all of finite moments of every order (the assumptions (2.1.1) of the source). Then for every `k`,
`𝔼 [N⁻¹ tr X_Nᵏ] → ∫ xᵏ dσ(x)`, the `k`-th moment of the semicircle law, which is the number of
noncrossing pair partitions of `{1, …, k}`. -/
theorem tendsto_expected_moment_wignerMatrixReal {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (Z : ℕ → ℕ → Ω → ℝ)
    (hmeas : ∀ i j, i ≤ j → Measurable (Z i j))
    (hindep : iIndepFun (fun p : {p : ℕ × ℕ // p.1 ≤ p.2} => Z p.1.1 p.1.2) P)
    (hoff : ∀ i j i' j', i < j → i' < j' → IdentDistrib (Z i j) (Z i' j') P P)
    (hdiag : ∀ i i', IdentDistrib (Z i i) (Z i' i') P P)
    (hmom : ∀ i j, i ≤ j → ∀ k : ℕ, Integrable (fun ω => Z i j ω ^ k) P)
    (hmean : ∀ i j, i ≤ j → ∫ ω, Z i j ω ∂P = 0)
    (hvar : ∀ i j, i < j → ∫ ω, Z i j ω ^ 2 ∂P = 1) (k : ℕ) :
    Tendsto (fun N : ℕ => ∫ ω, (N : ℝ)⁻¹ * Matrix.trace (wignerMatrixReal Z N ω ^ k) ∂P)
      atTop (𝓝 (∫ x, x ^ k ∂semicircleReal)) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · -- `N⁻¹ tr X_N⁰ = 1` for `N ≥ 1`, and `∫ x⁰ dσ = 1`.
    have h : ∀ N : ℕ, 1 ≤ N →
        ∫ ω, (N : ℝ)⁻¹ * Matrix.trace (wignerMatrixReal Z N ω ^ 0) ∂P = 1 := fun N hN => by
      have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
      simp [Matrix.trace_one, hN']
    rw [show ∫ x, x ^ 0 ∂semicircleReal = 1 by simp]
    exact tendsto_const_nhds.congr' ((eventually_ge_atTop 1).mono fun N hN => (h N hN).symm)
  -- The array `X i j = Z (min i j) (max i j)` agrees with `Z` for `i ≤ j` and is measurable.
  obtain ⟨X, hX, hXmeas⟩ : ∃ X : ℕ → ℕ → Ω → ℝ,
      (∀ i j, i ≤ j → X i j = Z i j) ∧ ∀ i j, Measurable (X i j) :=
    ⟨fun i j => Z (min i j) (max i j), fun i j h => by simp only [min_eq_left h, max_eq_right h],
      fun i j => hmeas _ _ min_le_max⟩
  have hXindep : iIndepFun (fun p : {p : ℕ × ℕ // p.1 ≤ p.2} => X p.1.1 p.1.2) P := by
    rw [show (fun p : {p : ℕ × ℕ // p.1 ≤ p.2} => X p.1.1 p.1.2) = fun p => Z p.1.1 p.1.2 from
      funext fun p => hX _ _ p.2]
    exact hindep
  have hXmean : ∀ i j, i ≤ j → ∫ ω, X i j ω ∂P = 0 := fun i j h => by
    rw [hX i j h]
    exact hmean i j h
  -- `𝔼 |X i j|ᵏ` is bounded: it takes one value off the diagonal and one on it.
  have hXint : ∀ i j, i ≤ j → Integrable (fun ω => |X i j ω| ^ k) P := fun i j h => by
    simpa only [hX i j h, abs_pow] using (hmom i j h k).abs
  have hXM : ∀ i j, i ≤ j →
      ∫ ω, |X i j ω| ^ k ∂P ≤ max (∫ ω, |Z 0 1 ω| ^ k ∂P) (∫ ω, |Z 0 0 ω| ^ k ∂P) :=
    fun i j h => by
      have hu : Measurable fun x : ℝ => |x| ^ k := (continuous_abs.pow k).measurable
      rw [hX i j h]
      rcases h.lt_or_eq with h | h
      · exact ((hoff i j 0 1 h one_pos).comp hu).integral_eq.trans_le (le_max_left _ _)
      · subst h
        exact ((hdiag i 0).comp hu).integral_eq.trans_le (le_max_right _ _)
  refine (tendsto_inv_mul_sum hk
      (fun N (w : Fin k → Fin N) => ∫ ω, ∏ t, X (walkEdge (fun s => (w s : ℕ)) t).1
        (walkEdge (fun s => (w s : ℕ)) t).2 ω ∂P)
      (fun N w => abs_integral_prod_le_mul P X hk hXint hXM _)
      (fun N w hw => integral_prod_eq_zero P X hXmeas hXindep hXmean hw)
      (fun N w hw => integral_prod_eq_one P X hXmeas hXindep (fun p hp => ?_) hw.1 hw.2)).congr
      fun N => ?_
  · -- A leading walk has no loop, and the off-diagonal entries have variance `1`.
    have hlt := fst_lt_snd_of_mem_walkEdges hw.1 hw.2 hp
    rw [hX _ _ hlt.le]
    exact hvar _ _ hlt
  · have h : ∀ ω, (N : ℝ)⁻¹ * Matrix.trace (wignerMatrixReal Z N ω ^ k) =
        ((N : ℝ) * Real.sqrt N ^ k)⁻¹ * ∑ w : Fin k → Fin N,
          ∏ t, X (walkEdge (fun s => (w s : ℕ)) t).1 (walkEdge (fun s => (w s : ℕ)) t).2 ω :=
      fun ω => by
        rw [inv_mul_trace_wignerMatrixReal_pow Z N hk, traceMoment]
        refine congrArg _ (Finset.sum_congr rfl fun w _ => Finset.prod_congr rfl fun t _ => ?_)
        rw [hX _ _ (walkEdge_fst_le_snd _ t)]
    simp_rw [h]
    rw [integral_const_mul, integral_finsetSum _ fun w _ =>
      integrable_prod_of_integrable_abs_pow P X hXmeas hk hXint _]

end MathlibExt.Probability.WignerMatrixMomentsWanted
