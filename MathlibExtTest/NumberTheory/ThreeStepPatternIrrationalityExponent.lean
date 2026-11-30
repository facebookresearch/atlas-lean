/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ThreeStepPatternApproximation
import MathlibExt.NumberTheory.ThreeStepPatternIrrationalityExponent
import MathlibExt.NumberTheory.ThueSiegelRoth
import Mathlib.RingTheory.Algebraic.Basic

open Filter MetaMathlibExt

private noncomputable def ξ : ℝ :=
  let q := threeStepPatternDen 2 (fun _ => 1)
  ∑' i : ℕ, (-1 : ℝ) ^ i / ((q i : ℝ) * q (i + 1))

-- With ω identically one, all log ratios are zero, including at the initial index.
private theorem constant_log_limsup :
    Filter.limsup (fun n : ℕ => ((Real.log (1 : ℝ) /
      Real.log (threeStepPatternDen 2 (fun _ => 1) (3 * n)) : ℝ) : EReal)) atTop = 0 := by
  simp

example : (4 : EReal) ≤ 4 + Filter.limsup (fun n : ℕ => ((Real.log (1 : ℝ) /
    Real.log (threeStepPatternDen 2 (fun _ => 1) (3 * n)) : ℝ) : EReal)) atTop := by
  rw [constant_log_limsup, add_zero]

-- At β = 2 and ω = 1, the reduced convergents with denominator d > 4 have
-- nonzero error at most 4/d⁴, strictly less than 1/d³.
private theorem cubic_approximants (N : ℕ) :
    ∃ r : ℚ, N < r.den ∧ ξ ≠ (r : ℝ) ∧ |ξ - (r : ℝ)| < 1 / (r.den : ℝ) ^ (3 : ℕ) := by
  let n := max N 4 + 1
  have hn : 1 ≤ n := by omega
  obtain ⟨r, -, hd, hne, herr⟩ :=
    threeStepPattern_exists_rat_approximation 2 (fun _ => 1) (fun _ => by decide) n hn
  have hN : N < r.den := by omega
  have hd₄ : (4 : ℝ) < r.den := by exact_mod_cast (show 4 < r.den by omega)
  refine ⟨r, hN, sub_ne_zero.mp (abs_pos.mp hne), herr.trans_lt ?_⟩
  norm_num only [Nat.cast_one, one_mul, Nat.reduceAdd, Nat.reducePow, show (2 : ℝ) ^ (2 : ℕ) = 4 by norm_num]
  rw [show (r.den : ℝ) ^ 4 = (r.den : ℝ) ^ 3 * r.den by ring,
    div_lt_div_iff₀ (by positivity) (by positivity), one_mul]
  calc
    _ < (r.den : ℝ) * (r.den : ℝ) ^ 3 := mul_lt_mul_of_pos_right hd₄ (by positivity)
    _ = _ := mul_comm _ _

private theorem cubic_liouville : LiouvilleWith 3 ξ := by
  refine ⟨1, frequently_atTop.2 fun N => ?_⟩
  obtain ⟨r, hr, hne, herr⟩ := cubic_approximants N
  refine ⟨r.den, hr.le, r.num, ?_, ?_⟩
  · simpa only [Rat.cast_def] using hne
  · rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    simpa only [Rat.cast_def] using herr

example : LiouvilleWith 3 ξ := cubic_liouville

-- The cubic approximants contradict Roth at ε = 1 without using the exponent theorem.
example : Transcendental ℤ ξ := by
  intro halgInt
  have halg : IsAlgebraic ℚ ξ := halgInt.extendScalars (by
    intro a b hab
    exact_mod_cast hab)
  have hirr := cubic_liouville.irrational (by norm_num)
  have hS := MathlibExt.NumberTheory.ThueSiegelRothWanted.thue_siegel_roth ξ halg hirr 1 (by norm_num)
  obtain ⟨N, hN⟩ := (hS.image Rat.den).bddAbove
  obtain ⟨r, hr, -, herr⟩ := cubic_approximants N
  have hmem : r ∈ {s : ℚ | |ξ - (s : ℝ)| < 1 / (s.den : ℝ) ^ (2 + (1 : ℝ))} := by
    change |ξ - (r : ℝ)| < 1 / (r.den : ℝ) ^ (2 + (1 : ℝ))
    rw [show (2 + 1 : ℝ) = (3 : ℕ) by norm_num, Real.rpow_natCast]
    exact herr
  exact hr.not_ge (hN (Set.mem_image_of_mem Rat.den hmem))

-- Public client at an exponent strictly below the independently computed bound 4.
example : LiouvilleWith 3 ξ := by
  refine (threeStepPattern_irrationalityExponent 2 (by decide) (fun _ => 1)
    (fun _ => by decide)).1 3 ?_
  simp only [Nat.cast_one, constant_log_limsup, add_zero]
  change ((3 : ℝ) : EReal) < ((2 + 2 : ℝ) : EReal)
  exact EReal.coe_lt_coe_iff.mpr (by norm_num)
