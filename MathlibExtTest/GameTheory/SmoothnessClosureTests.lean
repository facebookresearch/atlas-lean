/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.SmoothnessClosure

open MathlibExt.GameTheory.NoRegretDynamics
open scoped BigOperators

-- Two players. Playing true costs 3 when alone and 1 when both play true.
private def c (i : Bool) (s : Bool → Bool) : ℝ :=
  if s i then (if s (!i) then 1 else 3) else 0

-- A different strategy type; only the other player's action affects the cost.
private def d (i : Bool) (s : Bool → Fin 2) : ℝ :=
  if s (!i) = 1 then 2 else 0

private def e (i : Bool) (s : Bool → Bool) : ℝ := if s i then 0 else 2

private def scaled (α : ℝ) (i : Bool) (s : Bool → Bool) : ℝ := α * c i s
private def restricted (i : Bool) (s : Bool → {a : Bool // a = true}) : ℝ :=
  c i (fun j ↦ (s j).val)
private def product (i : Bool) (s : Bool → Bool × Fin 2) : ℝ :=
  c i (fun j ↦ (s j).1) + d i (fun j ↦ (s j).2)
private def added (i : Bool) (s : Bool → Bool) : ℝ := c i s + e i s

-- Compute both sides directly, independently of the closure rules and of the Lean encoding
-- of smoothness. Exact values catch incorrect cost transformations even when both still
-- satisfy a weak inequality.
private def inequalitySides {A : Type*} (cost : Bool → (Bool → A) → ℝ) (lam mu : ℝ)
    (s t : Bool → A) : ℝ × ℝ :=
  (∑ i, cost i (Function.update s i (t i)),
    lam * (∑ i, cost i t) + mu * (∑ i, cost i s))

-- A deviation from all-false toward all-true costs 3 each, while all-true costs 2 total.
example : inequalitySides (scaled 2) 3 0 (fun _ ↦ false) (fun _ ↦ true) = (12, 12) := by
  norm_num [inequalitySides, scaled, c, Fintype.univ_bool, Finset.sum_insert, Function.update_apply]

example : inequalitySides (scaled 0) 3 0 (fun _ ↦ false) (fun _ ↦ true) = (0, 0) := by
  norm_num [inequalitySides, scaled, c, Fintype.univ_bool, Finset.sum_insert, Function.update_apply]

-- A singleton restriction that retains the true action, not the zero-cost false action.
example : inequalitySides restricted 3 0 (fun _ ↦ ⟨true, rfl⟩) (fun _ ↦ ⟨true, rfl⟩) = (2, 6) := by
  norm_num [inequalitySides, restricted, c, Fintype.univ_bool, Finset.sum_insert, Function.update_apply]

-- From a mixed profile to all-true, the social costs are 3 and 2 respectively.
-- Enlarging (3, 0) to (4, 1) raises the right side from 6 to 11.
example : inequalitySides c 3 0 id (fun _ ↦ true) = (4, 6) ∧
    inequalitySides c 4 1 id (fun _ ↦ true) = (4, 11) := by
  norm_num [inequalitySides, c, Fintype.univ_bool, Finset.sum_insert, Function.update_apply]

-- The two product witnesses are separately tight in λ and μ. In the first one the second
-- game is at zero cost. In the second one the first game is at zero cost and changing one's
-- second action does not affect one's second cost; only the original profile contributes.
example : inequalitySides product 3 1 (fun _ ↦ (false, 0)) (fun _ ↦ (true, 0)) = (6, 6) := by
  norm_num [inequalitySides, product, c, d, Fintype.univ_bool, Finset.sum_insert, Function.update_apply]

example : inequalitySides product 3 1 (fun _ ↦ (false, 1)) (fun _ ↦ (false, 0)) = (4, 4) := by
  norm_num [inequalitySides, product, c, d, Fintype.univ_bool, Finset.sum_insert, Function.update_apply]

-- In the diagonal sum, the two deviators pay 2 and 3 respectively, and the target costs 5.
example : inequalitySides added 3 0 (fun _ ↦ false) id = (5, 15) := by
  norm_num [inequalitySides, added, c, e, Fintype.univ_bool, Finset.sum_insert, Function.update_apply]

-- Exercise the public API at the same concrete costs and parameters without using the
-- definitions of `IsSmooth` or `socialCost` to construct or inspect a witness.
example (hc : IsSmooth c 3 0) : IsSmooth (scaled 0) 3 0 ∧ IsSmooth (scaled 2) 3 0 :=
  ⟨hc.nonneg_smul (by norm_num), hc.nonneg_smul (by norm_num)⟩

example (hc : IsSmooth c 3 0) : IsSmooth restricted 3 0 :=
  hc.restrict_strategies (fun _ a ↦ a = true)

private theorem c_nonneg (i : Bool) (s : Bool → Bool) : 0 ≤ c i s := by
  unfold c
  split_ifs <;> norm_num

example (hc : IsSmooth c 3 0) : IsSmooth c 4 1 :=
  hc.mono_of_nonneg c_nonneg (by norm_num) (by norm_num)

example (hc : IsSmooth c 3 0) (hd : IsSmooth d 0 1) : IsSmooth product 3 1 := by
  have hd₀ (i : Bool) (s : Bool → Fin 2) : 0 ≤ d i s := by
    unfold d
    split_ifs <;> norm_num
  have h := hc.prod_max hd c_nonneg hd₀
  rw [max_eq_left (show (0 : ℝ) ≤ 3 by norm_num),
    max_eq_right (show (0 : ℝ) ≤ 1 by norm_num)] at h
  exact h

example (hc : IsSmooth c 3 0) (he : IsSmooth e 3 0) : IsSmooth added 3 0 := hc.add_cost he
