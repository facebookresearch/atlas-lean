/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.FiberBundle.ConfigurationProjection
import Mathlib.Tactic

noncomputable section

open ConfigurationProjection Complex

namespace ConfigurationProjectionTest

-- The normalized coordinate I lands at -1 for this *vertical* ordered pair. A formula
-- dividing by the length of the pair instead of its complex difference fails this test.
private def vertical : Conf 2 ℂ := ⟨![1, 1 + 2 * I], by
  intro i j e; fin_cases i <;> fin_cases j <;> norm_num [Complex.ext_iff] at *⟩

private def shape : Conf 2 {z : ℂ // z ≠ 0 ∧ z ≠ 1} :=
  ⟨![⟨I, I_ne_zero, by norm_num [Complex.ext_iff]⟩, ⟨-1, by norm_num, by norm_num⟩], by
    intro i j e; have h := congrArg Subtype.val e
    fin_cases i <;> fin_cases j <;> norm_num [Complex.ext_iff] at *⟩

private abbrev four := (pairChart 2).symm (vertical, shape)

example : four.val (Fin.natAdd 2 (0 : Fin 2)) = -1 ∧
    four.val (Fin.natAdd 2 (1 : Fin 2)) = 1 - 2 * I := by
  constructor <;> rw [four, pair_unnormalize] <;> norm_num [vertical, shape, Complex.ext_iff]

example : forget 2 2 four = vertical ∧ ((pairChart 2 four).2.val 0).val = I := by
  constructor
  · rw [← pair_front, four, Homeomorph.apply_symm_apply]
  · rw [four, Homeomorph.apply_symm_apply]; rfl

private def basicPair : Conf 2 ℂ := ⟨![0, 1], by
  intro i j h; fin_cases i <;> fin_cases j <;> norm_num at *⟩

example : (extend 2 2 basicPair).val (Fin.natAdd 2 (0 : Fin 2)) = 2 ∧
    (extend 2 2 basicPair).val (Fin.natAdd 2 (1 : Fin 2)) = 3 := by
  constructor <;> rw [extend_last] <;> norm_num [basicPair, Fin.sum_univ_two]

-- Move a retained tuple in its chosen neighborhood. An old exterior mobile point is fixed
-- by the chart inverse, while the retained labels take their new values.
example {n : ℕ} (u : Conf n ℂ) (v : chartDomain u) (b : Conf 1 (puncturedPlane u))
    (hex : ∀ i, diskRadius u ≤ dist (b.val 0).val (u.val i)) :
    let a := (localChart 1 u).symm (v, b)
    forget n 1 a.val = v.val ∧ a.val.val (Fin.natAdd n 0) = (b.val 0).val := by
  dsimp only
  constructor
  · rw [← chart_fst u, Homeomorph.apply_symm_apply]
  · rw [unchart_mark]; exact move_outside u v _ hex

example : ¬ IsCoveringMap (forget 0 1) ∧ IsCoveringMap (forget 2 0) := by
  rw [covering_iff, covering_iff]; decide

-- A genuinely nonidentity local motion: move a lone puncture by one eighth of its chart
-- radius and check that an exterior point at twice that radius stays put.
private def lone (z : ℂ) : Conf 1 ℂ := ⟨fun _ ↦ z, fun i j _ ↦ Subsingleton.elim i j⟩
private abbrev origin := lone 0
private abbrev r := diskRadius origin
private abbrev shifted := lone ((r / 8 : ℝ) : ℂ)
private lemma nearby : shifted ∈ chartDomain origin := by
  rw [mem_chartDomain_iff]; intro i
  change dist ((r / 8 : ℝ) : ℂ) 0 < r / (2 * (((1 : ℕ) : ℝ) + 1))
  have h : 0 < r := diskRadius_pos origin
  rw [dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  norm_num; linarith

example : ambientMove origin ⟨shifted, nearby⟩ 0 ≠ 0 ∧
    ambientMove origin ⟨shifted, nearby⟩ ((2 * r : ℝ) : ℂ) = ((2 * r : ℝ) : ℂ) := by
  have hr : 0 < r := diskRadius_pos origin
  constructor
  · change ambientMove origin ⟨shifted, nearby⟩ (origin.val 0) ≠ 0
    rw [move_mark]; change ((r / 8 : ℝ) : ℂ) ≠ 0; exact_mod_cast (show r / 8 ≠ 0 by positivity)
  · apply move_outside; intro i
    change r ≤ dist ((2 * r : ℝ) : ℂ) 0
    rw [dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]; linarith

end ConfigurationProjectionTest
