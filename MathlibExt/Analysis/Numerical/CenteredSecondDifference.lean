/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Topology.Order.IntermediateValue

/-!
# Centered differences for the second derivative

Adding two third-order Taylor expansions cancels the odd powers of the step.
Continuity of the fourth derivative gives a single interior point at which it
attains the average of the two resulting remainder values.

Source: D. Levy, *Introduction to Numerical Analysis*, §5.1, formula (5.6)
and its derivation, <https://www.math.umd.edu/~dlevy/resources/notes.pdf>.
-/

open Set

namespace MathlibExt.Analysis.Numerical

private theorem taylor_cubic_with_fourth {f : ℝ → ℝ} {x y : ℝ} (hne : x ≠ y)
    (hf : ContDiffOn ℝ 4 f (uIcc x y)) (hfx : ContDiffAt ℝ 4 f x) :
    ∃ z ∈ uIoo x y, f y = f x + (y - x) * deriv f x +
      (y - x) ^ 2 / 2 * iteratedDeriv 2 f x + (y - x) ^ 3 / 6 * iteratedDeriv 3 f x +
      (y - x) ^ 4 / 24 * iteratedDeriv 4 f z := by
  have hu := uniqueDiffOn_uIcc hne
  have hd := hf.differentiableOn_iteratedDerivWithin (m := 3) (by norm_num) hu
  obtain ⟨z, hz, ht⟩ := taylor_mean_remainder_lagrange hne hf.of_succ (hd.mono Ioo_subset_Icc_self)
  have atX (k : ℕ) (hk : (k : WithTop ℕ∞) ≤ 4) :
      iteratedDerivWithin k f (uIcc x y) x = iteratedDeriv k f x :=
    iteratedDerivWithin_eq_iteratedDeriv hu (hfx.of_le hk) left_mem_uIcc
  have atZ : iteratedDerivWithin 4 f (uIcc x y) z = iteratedDeriv 4 f z :=
    iteratedDerivWithin_eq_iteratedDeriv hu (hf.contDiffAt (Icc_mem_nhds_iff.mpr hz))
      (Ioo_subset_Icc_self hz)
  refine ⟨z, hz, ?_⟩
  norm_num [taylorWithinEval_succ, atX 1 (by norm_num), atX 2 (by norm_num),
    atX 3 (by norm_num), iteratedDeriv_one, atZ, smul_eq_mul, Nat.factorial] at ht
  linear_combination ht

/-- For a real function of class `C⁴` on `[x - h, x + h]` with `h > 0`, the centered
second-difference quotient equals the second derivative plus `h² / 12` times the fourth
derivative at an interior point of the interval. -/
public theorem exists_centered_second_difference_eq {f : ℝ → ℝ} {x h : ℝ}
    (hh : 0 < h) (hf : ContDiffOn ℝ 4 f (Icc (x - h) (x + h))) :
    ∃ ξ ∈ Ioo (x - h) (x + h),
      (f (x + h) - 2 * f x + f (x - h)) / h ^ 2 =
        iteratedDeriv 2 f x + h ^ 2 / 12 * iteratedDeriv 4 f ξ := by
  have hlx := sub_lt_self x hh
  have hxr := lt_add_of_pos_right x hh
  have hfx := hf.contDiffAt (Icc_mem_nhds_iff.mpr ⟨hlx, hxr⟩)
  have hleft : uIcc x (x - h) ⊆ Icc (x - h) (x + h) := by
    rw [uIcc_of_ge hlx.le]
    exact Icc_subset_Icc_right hxr.le
  have hright : uIcc x (x + h) ⊆ Icc (x - h) (x + h) := by
    rw [uIcc_of_le hxr.le]
    exact Icc_subset_Icc_left hlx.le
  obtain ⟨l, hl, hfl⟩ := taylor_cubic_with_fourth hlx.ne' (hf.mono hleft) hfx
  obtain ⟨r, hr, hfr⟩ := taylor_cubic_with_fourth hxr.ne (hf.mono hright) hfx
  rw [uIoo_of_ge hlx.le] at hl
  rw [uIoo_of_le hxr.le] at hr
  have hsub : Icc l r ⊆ Ioo (x - h) (x + h) := fun _ hz ↦
    ⟨hl.1.trans_le hz.1, hz.2.trans_lt hr.2⟩
  have hu := uniqueDiffOn_Icc (hlx.trans hxr)
  have hcont : ContinuousOn (iteratedDeriv 4 f) (Icc l r) := by
    refine ((hf.continuousOn_iteratedDerivWithin (m := 4) le_rfl hu).mono
      (hsub.trans Ioo_subset_Icc_self)).congr ?_
    intro y hy
    exact (iteratedDerivWithin_eq_iteratedDeriv hu (hf.contDiffAt (Icc_mem_nhds_iff.mpr (hsub hy)))
      (Ioo_subset_Icc_self (hsub hy))).symm
  let m := (iteratedDeriv 4 f l + iteratedDeriv 4 f r) / 2
  have hlr : l ≤ r := (hl.2.trans hr.1).le
  have hm : m ∈ iteratedDeriv 4 f '' Icc l r := by
    rcases le_total (iteratedDeriv 4 f l) (iteratedDeriv 4 f r) with h | h
    · apply intermediate_value_Icc hlr hcont
      constructor <;> dsimp only [m] <;> linarith
    · apply intermediate_value_Icc' hlr hcont
      constructor <;> dsimp only [m] <;> linarith
  obtain ⟨ξ, hξ, heq⟩ := hm
  refine ⟨ξ, hsub hξ, (div_eq_iff (pow_ne_zero 2 hh.ne')).2 ?_⟩
  rw [heq, hfl, hfr]
  dsimp only [m]
  ring

end MathlibExt.Analysis.Numerical
