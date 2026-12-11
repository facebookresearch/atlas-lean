/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.PowerSeries.Expand
public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.FieldTheory.RatFunc.Degree
public import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-!
# A nonrational lacunary series over the prime field

## References

* Keith Conrad, *Artin–Hasse-type series and roots of unity*, proof of Theorem 2.10.
-/

namespace PowerSeries
open scoped LaurentSeries PowerSeries RatFunc

private lemma no_root (p : ℕ) [Fact p.Prime] (r : RatFunc (ZMod p)) :
    r^p-r ≠ -RatFunc.X := by
  intro h
  have pp := (Fact.out : p.Prime).one_lt
  have xn : (RatFunc.X : RatFunc (ZMod p)) ≠ 0 := RatFunc.X_ne_zero
  have rn : r ≠ 0 := by rintro rfl; simp [(Fact.out : p.Prime).ne_zero,xn] at h
  have deg (n : ℕ) : (r^n).intDegree = n*r.intDegree := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ,RatFunc.intDegree_mul (pow_ne_zero _ rn) rn,ih]; push_cast; ring
  have ha : r^p + -r = -RatFunc.X := by simpa only [sub_eq_add_neg] using h
  have hb : r + -RatFunc.X = r^p := by linear_combination -h
  have A := RatFunc.intDegree_add_le (ha ▸ neg_ne_zero.mpr xn : r^p + -r ≠ 0)
  have B := RatFunc.intDegree_add_le (hb ▸ pow_ne_zero _ rn : r + -RatFunc.X ≠ 0)
  rw [ha,RatFunc.intDegree_neg,RatFunc.intDegree_X,deg,RatFunc.intDegree_neg] at A
  rw [hb,deg,RatFunc.intDegree_neg,RatFunc.intDegree_X] at B
  by_cases pos : 0<r.intDegree
  · have hi : r.intDegree < (p:ℤ)*r.intDegree := by
      nlinarith [mul_pos (by omega : (0:ℤ)<p-1) pos]
    omega
  · have hi : (p:ℤ)*r.intDegree ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) (le_of_not_gt pos)
    omega

private lemma coe_relation {F : Type*} [Field F] (p : ℕ) (r : RatFunc F)
    (f : PowerSeries F) (hr : (r : LaurentSeries F) = f) (e : f ^ p - f = -X) :
    r^p-r= -RatFunc.X := by
  let φ := algebraMap (RatFunc F) (LaurentSeries F)
  apply φ.injective
  rw [map_sub,map_pow,map_neg]
  change (r : LaurentSeries F)^p - (r : LaurentSeries F) =
    -((RatFunc.X : RatFunc F) : LaurentSeries F)
  rw [hr,RatFunc.coe_X,← PowerSeries.coe_X (R := F)]
  exact_mod_cast congrArg (HahnSeries.ofPowerSeries ℤ F) e

open Classical in
/-- **The lacunary series in the Artin–Hasse logarithmic derivative is not rational.**
Over the prime field the series with coefficient one at each power of $p$ and zero
elsewhere satisfies $f^p-f=-X$. In the Laurent series field it lies outside the image
of the rational function field.

Source: Keith Conrad, [*Artin–Hasse-type series and roots of unity*](https://kconrad.math.uconn.edu/blurbs/gradnumthy/AHrootofunity.pdf), proof of Theorem 2.10, pp. 6–7. This is the series appearing in the reduced logarithmic derivative $X\,\mathrm{AH}'/\mathrm{AH}$. The no-rational-root argument, left to the reader there, is derived here using degree at infinity. -/
public theorem artin_hasse_lacunary_log_derivative_nonrational (p : ℕ) [Fact p.Prime] :
    let f : PowerSeries (ZMod p) := mk fun n => if ∃ i : ℕ, n=p^i then 1 else 0
    f^p-f = -X ∧ (f : LaurentSeries (ZMod p)) ∉
      Set.range (fun r : RatFunc (ZMod p) => (r : LaurentSeries (ZMod p))) := by
  classical
  intro f
  have hp : p.Prime := Fact.out
  have expansion : expand p hp.ne_zero f=f^p := by
    simpa using FiniteField.PowerSeries.expand_card f
  have eqn : f^p=X + f - X - X := by
    rw [←expansion]; ext n
    rw [coeff_expand]; simp only [map_sub,map_add,coeff_X]
    simp only [f,coeff_mk]
    by_cases e : n=1
    · subst n; simp [hp.not_dvd_one,show ∃ i : ℕ, 1=p^i from ⟨0,rfl⟩]
    · have iff : (∃ i : ℕ, n=p^i) ↔ p ∣ n ∧ ∃ i : ℕ, n/p=p^i := by
        constructor
        · rintro ⟨i,rfl⟩; cases i with
          | zero => contradiction
          | succ i => exact ⟨dvd_pow_self _ (by omega),i,by
              rw [pow_succ,Nat.mul_div_cancel _ hp.pos]⟩
        · rintro ⟨dv,i,hi⟩; exact ⟨i+1,by rw [pow_succ,←hi,Nat.div_mul_cancel dv]⟩
      by_cases dv : p ∣ n <;> simp [e,iff,dv]
  have E : f^p-f= -X := by rw [eqn]; ring
  refine ⟨E,?_⟩; rintro ⟨r,hr⟩
  exact no_root p r (coe_relation p r f hr E)

end PowerSeries
