/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.SocialChoice.MetricDistortionBounds
import Mathlib.Tactic.NormNum

/-! # Checks for the bounds on metric distortion

For two voters and two candidates, every deterministic voting rule has distortion at least `3`,
the constant rule meets the `ε` form, and random dictatorship has distortion `2`, which no
randomized rule beats there. With one voter random dictatorship has distortion `1`, below the
bound `2` for an even number of voters. With four voters and three candidates it has distortion
`5 / 2`. The ranking of `Fin 3` by `<` puts `0` first, and when both of two voters rank `0`
first, random dictatorship chooses `0` with probability `1`. -/

namespace MathlibExtTest.GameTheory.SocialChoice.MetricDistortionBounds

open MathlibExt.GameTheory.SocialChoice.MetricDistortion
open MathlibExt.GameTheory.SocialChoice.MetricDistortionBounds
open MathlibExt.GameTheory.SocialChoice.ArrowWanted (Profile)
open scoped ENNReal

-- The strict total order on a finite type that ranks `a` above `b` when `e a < e b`.
private def rankBy {C : Type*} {n : ℕ} (e : C ≃ Fin n) : MathlibExt.Order.StrictTotalOrder C where
  lt a b := e a < e b
  irrefl _ := lt_irrefl _
  trans := lt_trans
  total h := lt_or_gt_of_ne (e.injective.ne h)

-- The ranking of `Fin 3` by `<` puts `0` first.
private theorem firstChoice_rankBy_refl : firstChoice (rankBy (Equiv.refl (Fin 3))) = 0 :=
  firstChoice_eq fun b hb => by
    change (0 : Fin 3) < b
    exact Fin.pos_iff_ne_zero.mpr hb

/-- For two voters and two candidates, every deterministic voting rule has distortion at least
`3`. -/
example (f : Profile (Fin 2) (Fin 2) → Fin 2) : 3 ≤ distortion f :=
  (three_le_distortion (by simp) (by simp) (by simp) f).2

/-- For two voters and two candidates and every `ε > 0`, the constant rule choosing `0` costs at
least `3 - ε` times the least social cost, which is positive, at some profile and consistent
pseudometric. -/
example (ε : ℝ) (hε : 0 < ε) :
    ∃ (σ : Profile (Fin 2) (Fin 2)) (d : PseudoMetric (Fin 2 ⊕ Fin 2) ℝ), IsConsistent σ d ∧
      0 < ⨅ c, socialCost d c ∧ (3 - ε) * ⨅ c, socialCost d c ≤ socialCost d 0 :=
  (three_le_distortion (by simp) (by simp) (by simp) (fun _ => (0 : Fin 2))).1 ε hε

/-- With two voters and two candidates, random dictatorship has distortion `2`. -/
example : randomizedDistortion (randomDictatorship (V := Fin 2) (C := Fin 2)) = 2 := by
  rw [(randomizedDistortion_randomDictatorship (V := Fin 2) (C := Fin 2)).1]
  norm_num

/-- With two voters and two candidates, no randomized voting rule has smaller distortion than
random dictatorship. -/
example (f : Profile (Fin 2) (Fin 2) → PMF (Fin 2)) :
    randomizedDistortion (randomDictatorship (V := Fin 2) (C := Fin 2)) ≤
      randomizedDistortion f := by
  have h := randomizedDistortion_randomDictatorship (V := Fin 2) (C := Fin 2)
  rw [h.1]
  refine le_trans (le_of_eq ?_) (h.2 (by simp) (by simp) f)
  norm_num

/-- With one voter and two candidates, random dictatorship has distortion `1`. -/
example : randomizedDistortion (randomDictatorship (V := Fin 1) (C := Fin 2)) = 1 := by
  rw [(randomizedDistortion_randomDictatorship (V := Fin 1) (C := Fin 2)).1]
  norm_num

/-- With four voters and three candidates, random dictatorship has distortion `5 / 2`. -/
example : randomizedDistortion (randomDictatorship (V := Fin 4) (C := Fin 3)) = 5 / 2 := by
  rw [(randomizedDistortion_randomDictatorship (V := Fin 4) (C := Fin 3)).1,
    show (3 : ℝ) - 2 / (Fintype.card (Fin 4) : ℝ) = 5 / 2 by norm_num,
    ENNReal.ofReal_div_of_pos (by norm_num)]
  norm_num

/-- The ranking of `Fin 3` by `<` puts `0` first. -/
example : firstChoice (rankBy (Equiv.refl (Fin 3))) = 0 :=
  firstChoice_rankBy_refl

/-- When both of two voters rank `0` first, random dictatorship chooses `0` with probability
`1`. -/
example : randomDictatorship (V := Fin 2) (fun _ => rankBy (Equiv.refl (Fin 3))) 0 = 1 := by
  simp only [randomDictatorship, PMF.map_apply, firstChoice_rankBy_refl, PMF.uniformFintype_apply,
    tsum_fintype, ite_true, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact ENNReal.mul_inv_cancel (by simp) (by simp)

end MathlibExtTest.GameTheory.SocialChoice.MetricDistortionBounds
