/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.MachineLearning.OptimisticOptimization.ShrinkingRegions
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Tests for geometrically shrinking regions

The source's Example 2 with `D = 1` and `a = b = 1`: the closed dyadic intervals
`[i 2^{-h}, (i + 1) 2^{-h}]` of `[0, 1]` form a tree of coverings, whose regions overlap at their
endpoints, and they shrink geometrically for `ℓ(x, y) = |x - y|` with `ν₁ = 2`, `ρ = 1/2` and
`ν₂ = 1/2`, the midpoints being the centers of the balls. Every region is then nonempty, and the
diameter of a region of depth `h` is at most `2 * (1/2) ^ h`. The tree, its regions, the
dissimilarity `closedAbsDist` and the geometric shrinking are public, for other test modules.
-/

namespace CSLibExtTest.MachineLearning.OptimisticOptimization

open Set Function Cslib.MachineLearning.OptimisticOptimization

/-! ## The closed dyadic tree of coverings of `[0, 1]` -/

/-- The closed dyadic tree of coverings of `[0, 1]`: the region `(h, i)` is the closed interval
`[i 2^{-h}, (i + 1) 2^{-h}]`. -/
public noncomputable def closedDyadicTree : TreeOfCoverings (Icc (0 : ℝ) 1) where
  region h i := Subtype.val ⁻¹' Icc ((i : ℝ) / 2 ^ h) ((i + 1) / 2 ^ h)
  measurableSet_region _ _ := measurable_subtype_coe measurableSet_Icc
  region_zero i := by
    ext x
    simp
  union_children h i := by
    rw [← preimage_union]
    congr 1
    push_cast
    have e₁ : 2 * (i : ℝ) / 2 ^ (h + 1) = i / 2 ^ h := by rw [pow_succ]; field_simp
    have e₂ : (2 * (i : ℝ) + 1 + 1) / 2 ^ (h + 1) = (i + 1) / 2 ^ h := by
      rw [pow_succ]; field_simp; ring
    have e₃ : (2 * (i : ℝ) + 1) / 2 ^ (h + 1) = (i + 1 / 2) / 2 ^ h := by
      rw [pow_succ]; field_simp
    rw [e₁, e₂, e₃]
    exact Icc_union_Icc_eq_Icc (by gcongr; linarith) (by gcongr; linarith)

public theorem mem_closedDyadicTree_region {h : ℕ} {i : Fin (2 ^ h)} {x : Icc (0 : ℝ) 1} :
    x ∈ closedDyadicTree.region h i ↔ (i : ℝ) ≤ 2 ^ h * x ∧ 2 ^ h * (x : ℝ) ≤ i + 1 := by
  simp only [closedDyadicTree, mem_preimage, mem_Icc]
  rw [div_le_iff₀ (by positivity), le_div_iff₀ (by positivity), mul_comm (x : ℝ)]

/-- The regions `[0, 1/2]` and `[1/2, 1]` of depth `1` share the point `1/2`. -/
example : (⟨1 / 2, by norm_num, by norm_num⟩ : Icc (0 : ℝ) 1) ∈
    closedDyadicTree.region 1 0 ∩ closedDyadicTree.region 1 1 := by
  simp only [mem_inter_iff, mem_closedDyadicTree_region]
  norm_num

/-! ## The dissimilarity `|x - y|` -/

/-- The dissimilarity `ℓ(x, y) = |x - y|` on `[0, 1]`. -/
public noncomputable def closedAbsDist : Dissimilarity (Icc (0 : ℝ) 1) where
  toFun x y := |(x : ℝ) - y|
  nonneg' _ _ := abs_nonneg _
  apply_self' _ := by simp

public theorem closedAbsDist_apply (x y : Icc (0 : ℝ) 1) :
    closedAbsDist x y = |(x : ℝ) - y| :=
  Dissimilarity.mk_apply _ _ _ x y

theorem two_pow_mul_abs_sub (h : ℕ) (a b : ℝ) : (2 : ℝ) ^ h * |a - b| = |2 ^ h * a - 2 ^ h * b| := by
  rw [← mul_sub, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ h)]

theorem two_pow_mul_half_rpow (h : ℕ) : (2 : ℝ) ^ h * (1 / 2 : ℝ) ^ (h : ℝ) = 1 := by
  rw [Real.rpow_natCast, ← mul_pow]
  norm_num

/-- The midpoint `(2 i + 1) 2^{-(h+1)}` of the region `(h, i)`, a point of `[0, 1]`. -/
noncomputable def midpoint' (h : ℕ) (i : Fin (2 ^ h)) : Icc (0 : ℝ) 1 :=
  ⟨(2 * i + 1) / 2 ^ (h + 1), by positivity, by
    have : (i : ℝ) + 1 ≤ 2 ^ h := by exact_mod_cast i.2
    rw [div_le_one (by positivity), pow_succ]
    linarith⟩

theorem two_pow_mul_midpoint' (h : ℕ) (i : Fin (2 ^ h)) :
    (2 : ℝ) ^ h * midpoint' h i = (2 * i + 1) / 2 := by
  simp only [midpoint', pow_succ]
  field_simp

/-- A point of the ball of radius `(1/2) (1/2) ^ h` about the midpoint of `(h, i)` lies strictly
inside the region `(h, i)`, in the coordinates of depth `h`. -/
theorem lt_of_mem_ball_midpoint' {h : ℕ} {i : Fin (2 ^ h)} {y : Icc (0 : ℝ) 1}
    (hy : y ∈ closedAbsDist.ball (midpoint' h i) (1 / 2 * (1 / 2 : ℝ) ^ (h : ℝ))) :
    (i : ℝ) < 2 ^ h * y ∧ 2 ^ h * (y : ℝ) < i + 1 := by
  rw [Dissimilarity.mem_ball, closedAbsDist_apply] at hy
  have key : (2 : ℝ) ^ h * |(midpoint' h i : ℝ) - y| <
      2 ^ h * (1 / 2 * (1 / 2 : ℝ) ^ (h : ℝ)) := mul_lt_mul_of_pos_left hy (by positivity)
  rw [two_pow_mul_abs_sub, two_pow_mul_midpoint', mul_left_comm, two_pow_mul_half_rpow,
    mul_one, abs_lt] at key
  constructor <;> linarith [key.1, key.2]

/-- The closed dyadic regions shrink geometrically for `|x - y|` with `ν₁ = 2`, `ρ = 1/2` and
`ν₂ = 1/2`. -/
public theorem closedDyadicTree_shrinksGeometrically :
    closedDyadicTree.ShrinksGeometrically closedAbsDist 2 (1 / 2) (1 / 2) := by
  intro h
  refine ⟨fun i x hx y hy ↦ ?_, midpoint' h, fun i ↦ ⟨?_, fun y hy ↦ ?_⟩, fun i j hij ↦ ?_⟩
  · rw [mem_closedDyadicTree_region] at hx hy
    have key : (2 : ℝ) ^ h * closedAbsDist x y ≤ 2 ^ h * (2 * (1 / 2 : ℝ) ^ (h : ℝ)) := by
      rw [closedAbsDist_apply, two_pow_mul_abs_sub, mul_left_comm, two_pow_mul_half_rpow, mul_one,
        abs_le]
      constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]
    exact le_of_mul_le_mul_left key (by positivity)
  · rw [mem_closedDyadicTree_region, two_pow_mul_midpoint']
    constructor <;> linarith
  · rw [mem_closedDyadicTree_region]
    have := lt_of_mem_ball_midpoint' hy
    constructor <;> linarith [this.1, this.2]
  · refine Set.disjoint_left.2 fun y hyi hyj ↦ hij (Fin.ext ?_)
    have hi := lt_of_mem_ball_midpoint' hyi
    have hj := lt_of_mem_ball_midpoint' hyj
    have h₁ : (i : ℝ) < j + 1 := by linarith [hi.1, hj.2]
    have h₂ : (j : ℝ) < i + 1 := by linarith [hj.1, hi.2]
    have : (i : ℕ) < j + 1 := by exact_mod_cast h₁
    have : (j : ℕ) < i + 1 := by exact_mod_cast h₂
    omega

/-- So every closed dyadic region is nonempty. -/
example (h : ℕ) (i : Fin (2 ^ h)) : (closedDyadicTree.region h i).Nonempty :=
  closedDyadicTree_shrinksGeometrically.region_nonempty h i

/-- And the diameter of a closed dyadic region of depth `h` is at most `2 * (1/2) ^ h`. -/
example (h : ℕ) (i : Fin (2 ^ h)) :
    closedAbsDist.ediam (closedDyadicTree.region h i) ≤ ENNReal.ofReal (2 * (1 / 2) ^ (h : ℝ)) :=
  closedDyadicTree_shrinksGeometrically.ediam_le h i

end CSLibExtTest.MachineLearning.OptimisticOptimization
