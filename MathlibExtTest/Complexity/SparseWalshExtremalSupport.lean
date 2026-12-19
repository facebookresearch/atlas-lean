/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.SparseWalshExtremalSupport
import Mathlib.Tactic.NormNum

open BooleanCube Finset
open scoped BigOperators

example {n : ℕ} (f : BoolCube n → ℝ) (hn : f ≠ 0)
    (support : ((univ : Finset (BoolCube n)).filter fun x => f x ≠ 0).card *
      ((univ : Finset (Finset (Fin n))).filter fun S => boolFourierCoeff n f S ≠ 0).card = 2^n)
    (x : BoolCube n) (hx : f x ≠ 0) :
    f x ^ 2 = ((univ : Finset (Finset (Fin n))).filter fun S => boolFourierCoeff n f S ≠ 0).card *
      (𝔼 y, f y^2) := by
  have h := sparse_walsh_extremal_support f hn
  exact h.2.2.mp (h.2.1.mpr support) x (mem_filter.mpr ⟨mem_univ _,hx⟩)

private lemma univ_cube_zero : (univ : Finset (BoolCube 0)) = {![]} := by decide
private lemma univ_sets_zero : (univ : Finset (Finset (Fin 0))) = {∅} := by decide
private lemma univ_cube_one : (univ : Finset (BoolCube 1)) = {![false], ![true]} := by decide
private lemma univ_sets_one : (univ : Finset (Finset (Fin 1))) = {∅, {0}} := by decide
private lemma univ_cube_two : (univ : Finset (BoolCube 2)) =
    {![false, false], ![false, true], ![true, false], ![true, true]} := by decide
private lemma univ_sets_two : (univ : Finset (Finset (Fin 2))) = {∅, {0}, {1}, {0, 1}} := by
  decide

/-- Signed equality on the two-dimensional cube: `f(a, b) = 2b` when `a = -1` and `0` otherwise
has `u = s = 2`, `E = 2` and `Q = 8 = s E²`. -/
example :
    let f : BoolCube 2 → ℝ := fun x => if x 0 then 0 else 2 * cubeVal (x 1)
    ((univ : Finset (BoolCube 2)).filter fun x => f x ≠ 0).card = 2 ∧
    ((univ : Finset (Finset (Fin 2))).filter fun S => boolFourierCoeff 2 f S ≠ 0).card = 2 ∧
    (𝔼 x, f x ^ 2) = 2 ∧ (𝔼 x, f x ^ 4) = 8 ∧
    (𝔼 x, f x ^ 4) = ((univ : Finset (Finset (Fin 2))).filter
      fun S => boolFourierCoeff 2 f S ≠ 0).card * (𝔼 x, f x ^ 2) ^ 2 := by
  intro f
  have hu : ((univ : Finset (BoolCube 2)).filter fun x => f x ≠ 0).card = 2 := by
    rw [univ_cube_two]; simp [f, Finset.filter_insert, Finset.filter_singleton]
  have hs : ((univ : Finset (Finset (Fin 2))).filter
      fun S => boolFourierCoeff 2 f S ≠ 0).card = 2 := by
    rw [univ_sets_two]
    simp [f, boolFourierCoeff, cubeChi, univ_cube_two, Finset.filter_insert,
      Finset.filter_singleton]
    decide
  have hf : f ≠ 0 := fun h => by simpa [f] using congrFun h ![false, true]
  have h := sparse_walsh_extremal_support f hf
  refine ⟨hu, hs, ?_, ?_, h.2.1.mpr (by rw [hu, hs]; norm_num)⟩
  · rw [expect_eq_sum_div_two_pow, univ_cube_two]; simp [f]; norm_num
  · rw [expect_eq_sum_div_two_pow, univ_cube_two]; simp [f]; norm_num

/-- A strict case on the one-dimensional cube: the table `(1, 2)` has `s = 2`, `E = 5/2` and
`Q = 17/2 < 25/2 = s E²`, so the support product `u s = 4` is not `2¹`. -/
example :
    let f : BoolCube 1 → ℝ := fun x => if x 0 then 2 else 1
    ((univ : Finset (Finset (Fin 1))).filter fun S => boolFourierCoeff 1 f S ≠ 0).card = 2 ∧
    (𝔼 x, f x ^ 2) = 5 / 2 ∧ (𝔼 x, f x ^ 4) = 17 / 2 ∧
    (𝔼 x, f x ^ 4) < ((univ : Finset (Finset (Fin 1))).filter
      fun S => boolFourierCoeff 1 f S ≠ 0).card * (𝔼 x, f x ^ 2) ^ 2 ∧
    ((univ : Finset (BoolCube 1)).filter fun x => f x ≠ 0).card *
      ((univ : Finset (Finset (Fin 1))).filter fun S => boolFourierCoeff 1 f S ≠ 0).card ≠
        2 ^ 1 := by
  intro f
  have hs : ((univ : Finset (Finset (Fin 1))).filter
      fun S => boolFourierCoeff 1 f S ≠ 0).card = 2 := by
    rw [univ_sets_one]
    simp [f, boolFourierCoeff, cubeChi, univ_cube_one, Finset.filter_insert,
      Finset.filter_singleton]
    norm_num
  have hE : (𝔼 x, f x ^ 2) = 5 / 2 := by
    rw [expect_eq_sum_div_two_pow, univ_cube_one]; simp [f]; norm_num
  have hQ : (𝔼 x, f x ^ 4) = 17 / 2 := by
    rw [expect_eq_sum_div_two_pow, univ_cube_one]; simp [f]; norm_num
  have lt : (𝔼 x, f x ^ 4) < ((univ : Finset (Finset (Fin 1))).filter
      fun S => boolFourierCoeff 1 f S ≠ 0).card * (𝔼 x, f x ^ 2) ^ 2 := by
    rw [hs, hE, hQ]; norm_num
  have hf : f ≠ 0 := fun h => by simpa [f] using congrFun h ![true]
  have h := sparse_walsh_extremal_support f hf
  exact ⟨hs, hE, hQ, lt, fun e => lt.ne (h.2.1.mpr e)⟩

/-- The zero-dimensional cube: a nonzero constant has `u = s = 1 = 2⁰`, so it attains equality
and its square is `s E` at the single point. -/
example (a : ℝ) (ha : a ≠ 0) :
    let f : BoolCube 0 → ℝ := fun _ => a
    (𝔼 x, f x ^ 4) = ((univ : Finset (Finset (Fin 0))).filter
      fun S => boolFourierCoeff 0 f S ≠ 0).card * (𝔼 x, f x ^ 2) ^ 2 ∧
    ∀ x, f x ^ 2 = ((univ : Finset (Finset (Fin 0))).filter
      fun S => boolFourierCoeff 0 f S ≠ 0).card * (𝔼 y, f y ^ 2) := by
  intro f
  have hu : ((univ : Finset (BoolCube 0)).filter fun x => f x ≠ 0).card = 1 := by
    rw [univ_cube_zero]; simp [f, ha]
  have hs : ((univ : Finset (Finset (Fin 0))).filter
      fun S => boolFourierCoeff 0 f S ≠ 0).card = 1 := by
    rw [univ_sets_zero]; simp [f, boolFourierCoeff, cubeChi, ha, Finset.filter_singleton]
  have hf : f ≠ 0 := fun h => ha (by simpa [f] using congrFun h ![])
  have h := sparse_walsh_extremal_support f hf
  have eq := h.2.1.mpr (by rw [hu, hs]; norm_num)
  exact ⟨eq, fun x => h.2.2.mp eq x (mem_filter.mpr ⟨mem_univ _, ha⟩)⟩
