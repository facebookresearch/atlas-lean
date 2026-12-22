/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.Real.Sqrt

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The selection step of dependent random choice

A finite weighted selection: among indices whose weight product is large, one index also carries
a small share of a nonnegative cost. This is the averaging step used by dependent random choice,
where the two weights are the densities of the two sampled slices and the cost is the mass that
the chosen slices put on a bad set.
-/

namespace AdditiveCombinatorics.DependentRandomChoice

open Finset

/-- A product bounded by a square is bounded by the corresponding multiple of the mean. -/
private theorem product_le_small_of_nonneg {u v k : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hk : 0 ≤ k) (h : u * v ≤ k ^ 2) : u * v ≤ k * (u + v) / 2 := by
  let r := Real.sqrt (u * v)
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hr2 : r ^ 2 = u * v := Real.sq_sqrt (mul_nonneg hu hv)
  have hrk : r ≤ k := by simpa only [Real.sqrt_sq hk] using Real.sqrt_le_sqrt h
  have hrm : r ≤ (u + v) / 2 := by
    have hsq : u * v ≤ ((u + v) / 2) ^ 2 := by nlinarith only [sq_nonneg (u - v)]
    simpa only [Real.sqrt_sq (by positivity : 0 ≤ (u + v) / 2)] using Real.sqrt_le_sqrt hsq
  calc
    u * v = r * r := by rw [← hr2, pow_two]
    _ ≤ k * ((u + v) / 2) := mul_le_mul hrk hrm hr hk
    _ = _ := by ring

/-- **The selection step of dependent random choice.** Let `u`, `v` and `f` be nonnegative on a
finite index set `S`, with `∑ i ∈ S, u i * v i > 0`. Write `W = ∑ i ∈ S, u i * v i`,
`U = ∑ i ∈ S, (u i + v i)` and `F = ∑ i ∈ S, f i`. Then some `i ∈ S` satisfies both
`(W / U) ^ 2 ≤ u i * v i` and `f i ≤ 2 * F / W * (u i * v i)`.

The indices with `u i * v i < (W / U) ^ 2` carry at most half of `W`, by comparison with the mean
of `u i + v i`; the remaining indices carry the other half, so one of them also keeps its cost
below the stated multiple of its weight.

This is the averaging in the proof of Lemma 10 of T. F. Bloom and O. Sisask, *The Kelley–Meka
bounds for sets free of three-term arithmetic progressions*,
[arXiv:2302.07211v3](https://arxiv.org/abs/2302.07211v3), §2.2, stated for arbitrary finite
weights rather than for the densities of sampled slices.

The source's Cauchy–Schwarz step gives the threshold with the denominator
`2 * √((∑ u) * (∑ v))`, which is the smaller denominator unless `∑ u = ∑ v`. That form follows
from this one: applying it to the rescaled weights `fun i => c * u i` and `fun i => v i / c`
with `c = √((∑ v) / (∑ u))` changes neither `u i * v i` nor the cost clause, and minimises
`∑ (u + v)` at `2 * √((∑ u) * (∑ v))`. -/
public theorem exists_large_product_and_small_cost {ι : Type*} (S : Finset ι) (u v f : ι → ℝ)
    (hu : ∀ i ∈ S, 0 ≤ u i) (hv : ∀ i ∈ S, 0 ≤ v i) (hf : ∀ i ∈ S, 0 ≤ f i)
    (hW : 0 < ∑ i ∈ S, u i * v i) :
    ∃ i ∈ S, ((∑ j ∈ S, u j * v j) / (∑ j ∈ S, (u j + v j))) ^ 2 ≤ u i * v i ∧
      f i ≤ 2 * (∑ j ∈ S, f j) / (∑ j ∈ S, u j * v j) * (u i * v i) := by
  classical
  let W := ∑ i ∈ S, u i * v i
  let U := ∑ i ∈ S, (u i + v i)
  let F := ∑ i ∈ S, f i
  have hU : 0 < U := by
    by_contra! h
    have hzero : U = 0 := le_antisymm h (sum_nonneg fun i hi => add_nonneg (hu i hi) (hv i hi))
    have hitem := (sum_eq_zero_iff_of_nonneg fun i hi => add_nonneg (hu i hi) (hv i hi)).1 hzero
    have hcontr : W = 0 := sum_eq_zero fun i hi => by
      have hi' : u i = 0 := by linarith only [hitem i hi, hu i hi, hv i hi]
      simp [hi']
    exact hW.ne' hcontr
  let k := W / U
  have hk : 0 < k := div_pos hW hU
  let high := S.filter (fun i => k ^ 2 ≤ u i * v i)
  let low := S.filter (fun i => ¬ k ^ 2 ≤ u i * v i)
  have hlow : (∑ i ∈ low, u i * v i) ≤ W / 2 := by
    calc
      _ ≤ ∑ i ∈ low, (k / 2) * (u i + v i) := sum_le_sum fun i hi => by
        obtain ⟨hiS, hi'⟩ := mem_filter.1 hi
        have h := product_le_small_of_nonneg (hu i hiS) (hv i hiS) hk.le
          (le_of_lt (lt_of_not_ge hi'))
        linarith only [h]
      _ = (k / 2) * ∑ i ∈ low, (u i + v i) := by rw [mul_sum]
      _ ≤ (k / 2) * U := mul_le_mul_of_nonneg_left
        (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
          fun i hi _ => add_nonneg (hu i hi) (hv i hi)) (by positivity)
      _ = W / 2 := by dsimp [k]; field_simp
  have hpartition : (∑ i ∈ high, u i * v i) + ∑ i ∈ low, u i * v i = W :=
    sum_filter_add_sum_filter_not _ _ _
  have hhigh : W / 2 ≤ ∑ i ∈ high, u i * v i := by linarith only [hpartition, hlow]
  have hhigh' : high.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty.mp h, sum_empty] at hhigh
    linarith only [hhigh, hW]
  let t := 2 * F / W
  have ht : 0 ≤ t := by
    dsimp [t, F]
    exact div_nonneg (mul_nonneg (by norm_num) (sum_nonneg hf)) hW.le
  by_contra! h
  have hstrict : (∑ i ∈ high, t * (u i * v i)) < ∑ i ∈ high, f i :=
    sum_lt_sum_of_nonempty hhigh' fun i hi => by
      obtain ⟨hiS, hprod⟩ := mem_filter.1 hi
      exact h i hiS hprod
  rw [← mul_sum] at hstrict
  have htotal : (∑ i ∈ high, f i) ≤ F :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun i hi _ => hf i hi
  have hmul : F = t * (W / 2) := by
    symm
    calc
      _ = F * (W * W⁻¹) := by dsimp [t]; ring
      _ = F := by rw [mul_inv_cancel₀ hW.ne', mul_one]
  have hcompare := mul_le_mul_of_nonneg_left hhigh ht
  linarith only [hstrict, htotal, hmul, hcompare]

end AdditiveCombinatorics.DependentRandomChoice
