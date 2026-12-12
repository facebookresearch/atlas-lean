/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Matrix.SunSpectralMatching
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open Matrix Polynomial Finset
open scoped Matrix.Norms.Frobenius

namespace MathlibExtTest.Analysis.Matrix.SunSpectralMatching

private abbrev swap : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]
private abbrev shift : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 0, 0]
private abbrev a : Fin 2 → ℂ := ![1, -1]
private abbrev b : Fin 2 → ℂ := fun _ => 0

-- The shift is defective: it is nonzero, with square zero. The source matrix is Hermitian.
private lemma swap_normal : IsStarNormal swap := by
  have h : star swap = swap := by ext i j; fin_cases i <;> fin_cases j <;> simp [swap, star_apply]
  exact ⟨by rw [h]⟩

private lemma swap_roots : univ.val.map a = swap.charpoly.roots := by
  have he : swap.charpoly = (X - C (1 : ℂ)) * (X - C (-1 : ℂ)) := by
    rw [charpoly_fin_two]; norm_num [swap, trace, Fin.sum_univ_two, det_fin_two]; ring
  rw [he, roots_mul (mul_ne_zero (X_sub_C_ne_zero _) (X_sub_C_ne_zero _)),
    roots_X_sub_C, roots_X_sub_C]
  simp [Fin.univ_val_map, List.ofFn_succ, a]; rfl

private lemma shift_roots : univ.val.map b = shift.charpoly.roots := by
  have he : shift.charpoly = X ^ 2 := by
    rw [charpoly_fin_two]; norm_num [shift, trace, Fin.sum_univ_two, det_fin_two]
  rw [he]; simp [b, two_nsmul]

-- In this example every permutation costs 2, whereas the squared Frobenius error is 1.
-- Thus Sun's factor is attained, and removing it would make the normal-to-arbitrary claim false.
example : (shift ≠ 0 ∧ shift ^ 2 = 0) ∧
    ∃ π : Equiv.Perm (Fin 2), (∑ i, ‖a i - b (π i)‖ ^ 2) ≤ 2 * ‖swap - shift‖ ^ 2 ∧
      (∀ τ : Equiv.Perm (Fin 2), (∑ i, ‖a i - b (τ i)‖ ^ 2) = 2) ∧ ‖swap - shift‖ ^ 2 = 1 := by
  obtain ⟨π, hπ⟩ := swap.sun_spectral_matching shift swap_normal a b swap_roots shift_roots
  refine ⟨⟨?_, ?_⟩, π, by simpa only [Nat.cast_ofNat] using hπ, ?_, ?_⟩
  · intro h; have e := congrArg (fun N : Matrix (Fin 2) (Fin 2) ℂ => N 0 1) h
    norm_num [shift] at e
  · ext i j; fin_cases i <;> fin_cases j <;> norm_num [shift, pow_two, Matrix.mul_apply,
      Fin.sum_univ_two]
  · intro τ; norm_num [a, b, Fin.sum_univ_two]
  · rw [frobenius_norm_def, ← Real.sqrt_eq_rpow]
    norm_num [swap, shift, Fin.sum_univ_two, Real.rpow_two, Matrix.sub_apply]

-- The empty spectral lists give zero cost without assuming a positive dimension.
example (A B : Matrix (Fin 0) (Fin 0) ℂ) (hA : IsStarNormal A) (x y : Fin 0 → ℂ)
    (hx : univ.val.map x = A.charpoly.roots) (hy : univ.val.map y = B.charpoly.roots) :
    ∃ π : Equiv.Perm (Fin 0), ∑ i, ‖x i - y (π i)‖ ^ 2 ≤ 0 := by
  obtain ⟨π, h⟩ := A.sun_spectral_matching B hA x y hx hy
  refine ⟨π, ?_⟩
  simpa only [Nat.cast_zero, zero_mul] using h

end MathlibExtTest.Analysis.Matrix.SunSpectralMatching
