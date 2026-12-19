/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.WalshMultiplicationIsometries
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open BooleanCube Finset
open scoped BigOperators

example {n : ℕ} (S : Finset (Fin n)) (g : BoolCube n → ℝ) :
    (∑ T, |boolFourierCoeff n (fun x => -1 * cubeChi n S x * g x) T|) =
      ∑ T, |boolFourierCoeff n g T| :=
  (walsh_multiplication_isometries (fun x => -1 * cubeChi n S x)).2.mpr
    ⟨S,-1,by norm_num,rfl⟩ g

/-- In dimension zero the multiplier `2` has spectral one-norm `2`: the constant `2` bounds
multiplication by it, and the constant `1` does not. -/
example :
    (∀ g : BoolCube 0 → ℝ, (∑ T, |boolFourierCoeff 0 (fun x => 2 * g x) T|) ≤
      2 * ∑ T, |boolFourierCoeff 0 g T|) ∧
    ¬ ∀ g : BoolCube 0 → ℝ, (∑ T, |boolFourierCoeff 0 (fun x => 2 * g x) T|) ≤
      1 * ∑ T, |boolFourierCoeff 0 g T| := by
  have hA : (∑ T, |boolFourierCoeff 0 (fun _ : BoolCube 0 => (2 : ℝ)) T|) = 2 := by
    simp [boolFourierCoeff_const, Subsingleton.elim (default : Finset (Fin 0)) ∅]
  refine ⟨((walsh_multiplication_isometries (fun _ => (2 : ℝ))).1 2).mpr hA.le, fun h => ?_⟩
  have := ((walsh_multiplication_isometries (fun _ => (2 : ℝ))).1 1).mp h
  simp only at this
  linarith

/-- On the one-dimensional cube the indicator of a point has spectral one-norm `1`, yet
multiplying by it kills the indicator of the other point, so it is not an isometric multiplier. -/
example :
    (∑ T, |boolFourierCoeff 1 (fun x => if x 0 then (1 : ℝ) else 0) T|) = 1 ∧
    ¬ ∀ g : BoolCube 1 → ℝ,
      (∑ T, |boolFourierCoeff 1 (fun x => (if x 0 then (1 : ℝ) else 0) * g x) T|) =
        ∑ T, |boolFourierCoeff 1 g T| := by
  have e : (univ : Finset (Finset (Fin 1))) = {∅, {0}} := by decide
  have norm1 (b : Bool) :
      (∑ T, |boolFourierCoeff 1 (fun x => if x 0 = b then (1 : ℝ) else 0) T|) = 1 := by
    rw [e, sum_pair (by decide)]
    simp only [boolFourierCoeff, cubeChi, ← (Equiv.funUnique (Fin 1) Bool).symm.sum_comp,
      Fintype.sum_bool, Fintype.card_fun]
    cases b <;> simp [cubeVal] <;> norm_num
  refine ⟨by simpa using norm1 true, fun h => ?_⟩
  have h0 := h (fun x => if x 0 = false then 1 else 0)
  have zero : (fun x : BoolCube 1 =>
      (if x 0 then (1 : ℝ) else 0) * (if x 0 = false then 1 else 0)) = fun _ => 0 := by
    funext x; cases x 0 <;> simp
  rw [zero, norm1 false] at h0
  simp at h0
