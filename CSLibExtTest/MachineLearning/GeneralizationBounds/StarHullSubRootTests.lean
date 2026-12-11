/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.GeneralizationBounds.StarHullSubRoot
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Tests for star hulls and sub-root functions

* **The hull of one function.** For the constant function `1` on a point, the hull contains `1/2`
  and `0` but not `2`, so the class `{1}` is not star-shaped around `0`.
* **Star-shaped classes.** The class of all functions is convex and contains `0`, so it is its own
  hull. The two coordinate axes of `Bool → ℝ` form a star-shaped class that is not convex.
* **Sub-root functions.** The square root and every constant are sub-root. The identity is not:
  its ratio `r / √r` increases. `1 / (1 + r)` has a nonincreasing ratio but is not nondecreasing.
  The ratio of the square root is not nonincreasing on `[0, ∞)`, where Lean's `0 / 0 = 0`
  gives the value `0` at `r = 0`, so the restriction to positive radii is needed.
-/

open Set
open scoped NNReal
open CSLibExt.MachineLearning.GeneralizationBounds

namespace CSLibExtTest.MachineLearning.GeneralizationBounds

/-! ### The hull of a single function -/

private def oneFun : Unit → ℝ := fun _ => 1

private theorem oneFun_ne_zero : oneFun ≠ 0 := fun h => by
  simpa [oneFun] using congrFun h ()

example : (fun _ => (1 / 2 : ℝ)) ∈ starHull {oneFun} (singleton_nonempty oneFun) := by
  refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, oneFun, rfl, ?_⟩
  funext x
  simp [oneFun]

example : (fun _ => (2 : ℝ)) ∉ starHull {oneFun} (singleton_nonempty oneFun) := by
  rintro ⟨a, ⟨-, ha⟩, f, rfl, h⟩
  have := congrFun h ()
  simp [oneFun] at this
  linarith

example : starHull {oneFun} (singleton_nonempty oneFun) ≠ {oneFun} := by
  intro h
  have h0 : (0 : Unit → ℝ) ∈ starHull {oneFun} (singleton_nonempty oneFun) :=
    ⟨0, ⟨le_rfl, zero_le_one⟩, oneFun, rfl, zero_smul ℝ oneFun⟩
  rw [h, mem_singleton_iff] at h0
  exact oneFun_ne_zero h0.symm

example : ¬ StarConvex ℝ 0 ({oneFun} : Set (Unit → ℝ)) := by
  rw [← starHull_eq_self_iff (singleton_nonempty oneFun)]
  intro h
  have h0 : (0 : Unit → ℝ) ∈ starHull {oneFun} (singleton_nonempty oneFun) :=
    ⟨0, ⟨le_rfl, zero_le_one⟩, oneFun, rfl, zero_smul ℝ oneFun⟩
  rw [h, mem_singleton_iff] at h0
  exact oneFun_ne_zero h0.symm

/-! ### Star-shaped classes -/

example : starHull (univ : Set (Unit → ℝ)) ⟨0, mem_univ _⟩ = univ :=
  starHull_eq_self_of_convex convex_univ (mem_univ _)

/-- The union of the two coordinate axes of `Bool → ℝ`. -/
private def crossAxes : Set (Bool → ℝ) := {f | f false * f true = 0}

private theorem zero_mem_crossAxes : (0 : Bool → ℝ) ∈ crossAxes := by simp [crossAxes]

example : starHull crossAxes ⟨0, zero_mem_crossAxes⟩ = crossAxes := by
  refine (starHull_eq_self_iff _).2 (starConvex_zero_iff.2 ?_)
  intro f hf a _ _
  change (a • f) false * (a • f) true = 0
  simp only [Pi.smul_apply, smul_eq_mul]
  have hf' : f false * f true = 0 := hf
  calc a * f false * (a * f true) = a * a * (f false * f true) := by ring
    _ = 0 := by rw [hf', mul_zero]

example : ¬ Convex ℝ crossAxes := by
  intro h
  have he₁ : (fun b : Bool => if b then (1 : ℝ) else 0) ∈ crossAxes := by simp [crossAxes]
  have he₂ : (fun b : Bool => if b then (0 : ℝ) else 1) ∈ crossAxes := by simp [crossAxes]
  have hmid := h he₁ he₂ (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num)
  change ((1 / 2 : ℝ) • (fun b : Bool => if b then (1 : ℝ) else 0) +
      (1 / 2 : ℝ) • fun b : Bool => if b then (0 : ℝ) else 1) false *
    ((1 / 2 : ℝ) • (fun b : Bool => if b then (1 : ℝ) else 0) +
      (1 / 2 : ℝ) • fun b : Bool => if b then (0 : ℝ) else 1) true = 0 at hmid
  norm_num at hmid

/-! ### Sub-root functions -/

example : IsSubRoot NNReal.sqrt := by
  refine ⟨NNReal.sqrt.monotone, fun r hr s hs _ => ?_⟩
  have hr' : 0 < Real.sqrt r := Real.sqrt_pos.2 (by exact_mod_cast hr)
  have hs' : 0 < Real.sqrt s := Real.sqrt_pos.2 (by exact_mod_cast hs)
  simp only [Real.coe_sqrt, div_self hr'.ne', div_self hs'.ne', le_refl]

example (c : ℝ≥0) : IsSubRoot (fun _ => c) := by
  refine ⟨monotone_const, fun r hr s _ hrs => ?_⟩
  have hr' : 0 < Real.sqrt r := Real.sqrt_pos.2 (by exact_mod_cast hr)
  exact div_le_div_of_nonneg_left c.coe_nonneg hr'
    (Real.sqrt_le_sqrt (by exact_mod_cast hrs))

example : ¬ IsSubRoot id := by
  rintro ⟨-, h⟩
  have := h (by norm_num : (1 : ℝ≥0) ∈ Ioi 0) (by norm_num : (4 : ℝ≥0) ∈ Ioi 0)
    (by norm_num : (1 : ℝ≥0) ≤ 4)
  have h4 : Real.sqrt ((4 : ℝ≥0) : ℝ) = 2 := by
    rw [show ((4 : ℝ≥0) : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  simp only [id, NNReal.coe_one, Real.sqrt_one, div_one, h4] at this
  norm_num at this

example : ¬ IsSubRoot (fun r => (1 + r)⁻¹) := by
  rintro ⟨h, -⟩
  have := h (zero_le_one : (0 : ℝ≥0) ≤ 1)
  rw [← NNReal.coe_le_coe] at this
  norm_num at this

example : AntitoneOn (fun r : ℝ≥0 => (((1 + r)⁻¹ : ℝ≥0) : ℝ) / Real.sqrt r) (Ioi 0) := by
  intro r hr s _ hrs
  have hr' : 0 < Real.sqrt r := Real.sqrt_pos.2 (by exact_mod_cast hr)
  have hrs' : (r : ℝ) ≤ s := by exact_mod_cast hrs
  simp only [NNReal.coe_inv, NNReal.coe_add, NNReal.coe_one, div_eq_mul_inv, ← mul_inv]
  apply inv_anti₀ (by positivity)
  exact mul_le_mul (by linarith) (Real.sqrt_le_sqrt hrs') hr'.le (by positivity)

example : ¬ AntitoneOn (fun r : ℝ≥0 => (NNReal.sqrt r : ℝ) / Real.sqrt r) (Ici 0) := by
  intro h
  have := h (mem_Ici.2 le_rfl) (mem_Ici.2 zero_le_one) zero_le_one
  norm_num at this

end CSLibExtTest.MachineLearning.GeneralizationBounds
