/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.Calculus.IntervalInverseDerivative
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Add

open Set Real

private abbrev I := Icc (-1 : ℝ) 1
private def rev (x : ℝ) := -x
private theorem rev_map : MapsTo rev I I := by
  intro x hx
  exact ⟨by dsimp [rev]; linarith [hx.2], by dsimp [rev]; linarith [hx.1]⟩
private theorem rev_inv : InvOn rev rev I I := ⟨fun _ _ => neg_neg _, fun _ _ => neg_neg _⟩
private theorem rev_strict : StrictAntiOn rev I := fun _ _ _ _ h => neg_lt_neg h
private theorem rev_deriv (x : ℝ) : HasDerivWithinAt rev (-1) I x :=
  (hasDerivAt_id x).neg.hasDerivWithinAt
private theorem two_points : I.Nontrivial := ⟨0, by norm_num, 1, by norm_num, zero_ne_one⟩

-- Reversal exchanges the left and right endpoints. Both derivatives are relative.
example : HasDerivWithinAt rev (-1) I 1 := by
  simpa [rev] using hasDerivWithinAt_inverse_interval (I := I) (J := I)
    (x := -1) (by norm_num) (Or.inr rev_strict) rev_map rev_map rev_inv (rev_deriv _) (by norm_num)

example : ContDiffOn ℝ 1 rev I := by
  refine contDiffOn_inverse_interval two_points (Or.inr rev_strict) rev_map rev_map rev_inv ?_ ?_
  · change ContDiffOn ℝ 1 (fun x : ℝ => -x) I
    fun_prop
  · intro x hx
    rw [(rev_deriv x).derivWithin (uniqueDiffOn_Icc (by norm_num : (-1 : ℝ) < 1) x hx)]
    norm_num

example : DifferentiableWithinAt ℝ rev I (-1) := by
  apply (differentiableWithinAt_iff_inverse_deriv_ne_zero (x := -1) (by norm_num) two_points
    (Or.inr rev_strict.antitoneOn) rev_map rev_map rev_inv (rev_deriv _)).mpr
  norm_num

-- The inverse of square root is squaring on the closed positive half-line. Its derivative
-- vanishes at the endpoint, so square root has no finite right derivative there.
example : ¬ DifferentiableWithinAt ℝ sqrt (Ici 0) 0 := by
  have hi : InvOn (fun t : ℝ => t^2) sqrt (Ici 0) (Ici 0) :=
    ⟨fun _ hx => sq_sqrt hx, fun _ hx => sqrt_sq hx⟩
  have hz : HasDerivWithinAt (fun t : ℝ => t^2) 0 (Ici 0) (sqrt 0) := by
    simpa using (hasDerivAt_pow 2 (0 : ℝ)).hasDerivWithinAt (s := Ici 0)
  intro h
  exact (differentiableWithinAt_iff_inverse_deriv_ne_zero (x := 0) (by simp)
    ⟨0, by simp, 1, by simp, zero_ne_one⟩ (Or.inl strictMonoOn_sqrt.monotoneOn)
    (fun x _ => sqrt_nonneg x) (fun x _ => sq_nonneg x) hi hz).mp h rfl
