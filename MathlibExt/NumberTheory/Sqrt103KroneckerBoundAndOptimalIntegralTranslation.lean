/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! # A translated integral basis for the Kronecker bound at square root of 103 -/

namespace MetaMathlibExt

/-- **The best integral translates of the square-root basis at 103 save exactly 100.**
For the integral basis $(1,\sqrt{103}-k)$ let $C(k)$ multiply the sums of the absolute
values of the basis elements in the two real embeddings. This bounds the absolute norm
in terms of the two basis coefficients. Among these integral translates, precisely
$k=10,-10$ give the least value, $4+2\sqrt{103}$ instead of $104+2\sqrt{103}$.

Source: K. Conrad, [*Ideal classes and the Kronecker bound*](https://kconrad.math.uconn.edu/blurbs/gradnumthy/classgroupKronecker.pdf),
(2.2) and (2.4), pp. 2–3, and Example 4.5, p. 11. The exact constants and minimization
among integral translates are derived here. -/
public theorem sqrt_103_kronecker_bound_and_optimal_integral_translation :
    let s := Real.sqrt 103
    let C (k : ℤ) := (1+|s-k|)*(1+|-s-k|)
    C 0 = 104+2*s ∧ C 10 = 4+2*s ∧ C 0-C 10 = 100 ∧
    (∀ k : ℤ, C 10 ≤ C k ∧ (C k=C 10 ↔ k=10 ∨ k= -10)) ∧
    ∀ k a b : ℤ, |((a:ℝ)+b*(s-k))*(a+b*(-s-k))| ≤ (max |(a:ℝ)| |(b:ℝ)|)^2 * C k := by
  let s := Real.sqrt 103
  let C (k : ℤ) := (1+|s-k|)*(1+|-s-k|)
  have sq : s^2=103 := Real.sq_sqrt (by norm_num)
  have pos : 0≤s := Real.sqrt_nonneg _
  have lo : 10<s := by nlinarith
  have hi : s<11 := by nlinarith
  have sym (k : ℤ) : C (-k)=C k := by
    dsimp only [C]; push_cast; rw [show s- -(k:ℝ)= -(-s-k) by ring,
      show -s- -(k:ℝ)= -(s-k) by ring,abs_neg,abs_neg,mul_comm]
  have inner (k : ℤ) (h : 0≤k) (l : k≤10) : C k=104+2*s-(k:ℝ)^2 := by
    have a : (0:ℝ)≤k := by exact_mod_cast h
    have b : (k:ℝ)≤10 := by exact_mod_cast l
    dsimp only [C]; rw [abs_of_pos (by linarith : 0<s-(k:ℝ)),abs_of_neg (by linarith : -s-(k:ℝ)<0)]
    nlinarith
  have outer (k : ℤ) (h : 11≤k) : C k=((k:ℝ)+1)^2-103 := by
    have a : (11:ℝ)≤k := by exact_mod_cast h
    dsimp only [C]; rw [abs_of_neg (by linarith : s-(k:ℝ)<0),abs_of_neg (by linarith : -s-(k:ℝ)<0)]
    nlinarith
  have az : C 0=104+2*s := by simpa using inner 0 (by decide) (by decide)
  have atn : C 10=4+2*s := by rw [inner 10 (by decide) (by decide)]; push_cast; ring
  have aux (k : ℤ) (H : 0≤k) : C 10 ≤ C k ∧ (C k=C 10 ↔ k=10) := by
    rw [atn]; by_cases l : k≤10
    · rw [inner k H l]; have a : (0:ℝ)≤k := by exact_mod_cast H
      have b : (k:ℝ)≤10 := by exact_mod_cast l
      constructor
      · nlinarith [mul_nonneg (sub_nonneg.mpr b) (show 0≤10+(k:ℝ) by positivity)]
      · constructor
        · intro e; have K : (k:ℝ)=10 := by nlinarith [sq_nonneg (k:ℝ)]
          exact_mod_cast K
        · rintro rfl; norm_num; ring
    · rw [outer k (by omega)]; have a : (11:ℝ)≤k := by exact_mod_cast (show 11≤k by omega)
      have gap : 4+2*s<((k:ℝ)+1)^2-103 := by nlinarith [sq_nonneg ((k:ℝ)-11)]
      exact ⟨gap.le,iff_of_false (ne_of_gt gap) (by omega)⟩
  refine ⟨az,atn,by change C 0-C 10=100; rw [az,atn]; ring,?_,?_⟩
  · intro k; by_cases hk : 0≤k
    · have B := aux k hk; exact ⟨B.1,by rw [B.2]; omega⟩
    · have B := aux (-k) (by omega); rw [sym] at B; exact ⟨B.1,by rw [B.2]; omega⟩
  · intro k a b; let m := max |(a:ℝ)| |(b:ℝ)|
    have bnd (u : ℝ) : |(a:ℝ)+b*u| ≤ m*(1+|u|) := by
      calc
        _ ≤ |(a:ℝ)| + |(b:ℝ)*u| := abs_add_le ..
        _ ≤ m + m*|u| := by
          rw [abs_mul]
          exact add_le_add (le_max_left ..)
            (mul_le_mul_of_nonneg_right (le_max_right ..) (abs_nonneg _))
        _ = _ := by ring
    rw [abs_mul]; exact (mul_le_mul (bnd _) (bnd _) (abs_nonneg _)
      (by dsimp [m]; positivity)).trans_eq (by dsimp [C]; ring)

end MetaMathlibExt
