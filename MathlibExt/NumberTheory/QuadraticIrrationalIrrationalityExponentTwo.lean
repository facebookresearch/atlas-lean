/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.DiophantineApproximation.IrrationalityExponent
public import MathlibExt.NumberTheory.ContinuedFractions.LagrangePeriodic
import Mathlib.NumberTheory.DiophantineApproximation.Basic
import Mathlib.NumberTheory.Transcendental.Liouville.Basic
import Mathlib.RingTheory.Localization.Integral
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The approximation exponent of a real quadratic irrational -/

namespace MetaMathlibExt
open Filter Polynomial Real
open scoped nonZeroDivisors ENNReal

/-- **Every real quadratic irrational has irrationality exponent two.**
Let $x$ be real and algebraic of degree two over the rationals. Then the supremum of
the exponents $t$ for which $|x-p/q|<1/q^t$ has infinitely many reduced rational
approximations is exactly two.

Source: P. L. Clark, [*Supplementary Lecture Notes on Elliptic Curves*](https://web.archive.org/web/20210107203142id_/http://math.uga.edu/~pete/8430Elliptic_Curves.pdf),
§14.1, Corollary 14.5, p. 81. The formal result uses the standard supremum convention for
the exponent, consistent with Theorems 14.1 and 14.3 of the same notes. -/
public theorem quadratic_irrational_irrationality_exponent_two (x : ℝ)
    (hx : IsRealQuadraticIrrational x) : Real.irrationalityExponent x = 2 := by
  obtain ⟨hi,hd⟩ := hx
  have irr : Irrational x := by
    rintro ⟨q,rfl⟩; rw [show (q:ℝ)=algebraMap ℚ ℝ q by rfl,minpoly.eq_X_sub_C,
      natDegree_X_sub_C] at hd; contradiction
  let P := minpoly ℚ x
  let F := IsLocalization.integerNormalization ℤ⁰ P
  obtain ⟨c,hc,E⟩ := IsLocalization.integerNormalization_spec ℤ⁰ P
  change F.map (algebraMap ℤ ℚ)=(c:ℤ) • P at E
  have D : F.natDegree=2 := by
    rw [← Polynomial.natDegree_map_eq_of_injective (f:=algebraMap ℤ ℚ)
        (Int.cast_injective (α:=ℚ)) F,E,
      Polynomial.natDegree_smul _ (nonZeroDivisors.coe_ne_zero ⟨c,hc⟩)]
    exact hd
  have Z : F ≠ 0 := by intro e; simp [e] at D
  have root : (F.map (algebraMap ℤ ℝ)).eval x=0 := by
    rw [Polynomial.eval_map_algebraMap,← Polynomial.aeval_map_algebraMap ℚ x F,E]
    simp [P,minpoly.aeval]
  obtain ⟨A,hA,lower⟩ := Liouville.exists_pos_real_of_irrational_root irr Z root
  rw [D] at lower
  apply le_antisymm
  · by_contra! bad
    obtain ⟨s,_,h₂,hs⟩ := ENNReal.lt_iff_exists_real_btwn.mp bad
    have s2 : 2<s :=
      (ENNReal.ofReal_lt_ofReal_iff (ENNReal.ofReal_pos.mp (zero_le.trans_lt h₂))).mp
        (by simpa using h₂)
    let t := (s+2)/2
    have t2 : 2<t := by dsimp [t]; linarith
    have st : t<s := by dsimp [t]; linarith
    have freq := (Real.liouvilleWith_of_lt_irrationalityExponent hs).frequently_lt_rpow_neg st
    have grow := ((tendsto_rpow_atTop (sub_pos.mpr t2)).comp tendsto_natCast_atTop_atTop).eventually
      (eventually_gt_atTop A)
    obtain ⟨n,⟨⟨m,_,bound⟩,big,np⟩⟩ :=
      (freq.and_eventually (grow.and (eventually_gt_atTop 0))).exists
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero np.ne'
    have L := lower m k
    let v : ℝ := (k:ℝ)+1
    have vp : 0<v := by dsimp [v]; positivity
    change A < ((k+1:ℕ):ℝ)^(t-2) at big
    push_cast at big bound; change A < v^(t-2) at big
    change |x-(m:ℝ)/v| < v^(-t) at bound
    change 1 ≤ v^2*(|x-(m:ℝ)/v| * A) at L
    have B := mul_lt_mul_of_pos_right bound hA
    have C := mul_lt_mul_of_pos_left big (Real.rpow_pos_of_pos vp (-t))
    have W : v^(-t)*v^(t-2)*v^2=1 := by
      rw [← Real.rpow_add vp,← Real.rpow_natCast v 2,← Real.rpow_add vp]; ring_nf; simp
    nlinarith [mul_lt_mul_of_pos_right (B.trans C) (sq_pos_of_pos vp)]
  · apply Real.le_irrationalityExponent_of_infinite
    intro t ht h₂
    have h : t<2 := (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mp (by simpa using h₂)
    apply (Real.infinite_rat_abs_sub_lt_one_div_den_sq_of_irrational irr).mono
    intro q H; simp only [Set.mem_ofPred_eq] at H ⊢
    apply lt_of_lt_of_le H; apply one_div_le_one_div_of_le (by positivity)
    rw [← Real.rpow_natCast (q.den:ℝ) 2]; apply Real.rpow_le_rpow_of_exponent_le
    · exact_mod_cast q.pos
    · simpa using h.le

end MetaMathlibExt
