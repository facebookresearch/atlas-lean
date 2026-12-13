/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.CauchyAnnulusScaleProjection
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

-- At one normalized separation the optimizing window is precisely [1/2,2].
-- Check its boundaries independently in the original pair of Cauchy densities.
example (a x : ℝ) (sq : a^2=175/256) (px : 0<x) :
    let s : ℝ := 9/16
    let K := fun z t : ℝ => t/(z^2+t^2)
    ((K (x-a) s+K (x+a) s)/2>K x 1 ↔ 1/2<x ∧ x<2) := by
  intro s K; dsimp only [K]; have sp : 0<s := by norm_num [s]
  have p : 0<(x-a)^2+s^2 := add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos sp)
  have q : 0<(x+a)^2+s^2 := add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos sp)
  have id : ((s/((x-a)^2+s^2)+s/((x+a)^2+s^2))/2-1/(x^2+1))*
      (((x-a)^2+s^2)*((x+a)^2+s^2)*(x^2+1))=(7/16)*(x-1/2)*(x+1/2)*(2-x)*(2+x) := by
    field_simp; dsimp only [s]; ring_nf; nlinarith only [sq,congrArg (·^2) sq,
      congrArg (fun z => z*x^2) sq]
  rw [one_pow]
  have den := mul_pos (mul_pos p q) (by positivity : 0<x^2+1)
  have cmp : (s/((x-a)^2+s^2)+s/((x+a)^2+s^2))/2>1/(x^2+1) ↔
      0<(7/16)*(x-1/2)*(x+1/2)*(2-x)*(2+x) := by
    rw [←id,mul_pos_iff_of_pos_right den,sub_pos]
  rw [cmp]
  constructor
  · intro h; by_contra! bad; rcases le_or_gt x (1/2) with lo|lo
    · exact h.not_ge (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by norm_num) (by linarith))
          (by positivity)) (by linarith)) (by positivity))
    · have hi := bad lo; exact h.not_ge (mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)) (by positivity))
  · rintro ⟨lo,hi⟩; exact mul_pos (mul_pos (mul_pos (mul_pos (by norm_num) (sub_pos.mpr lo))
      (by positivity)) (sub_pos.mpr hi)) (by positivity)
