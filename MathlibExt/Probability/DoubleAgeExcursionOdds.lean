/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Doubly aged excursion cohorts

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, walk transition matrices, p. 36. Vadhan describes finite walks using transitions. The
unknown survival conditioning ages and recovery from two selected cohorts are derived here.
-/

@[expose] public section
namespace MathlibExt.Probability.DoubleAgeExcursionOdds

/-- **Residual survival in a two-branch excursion retained beyond a hidden age.**
At entrance the odds of the higher holding rate $b$ versus $a$ are $o$. Surviving
$h$ ticks multiplies those odds by $(b/a)^h$. Report the chance of a further $j$
holds in the selected cohort; the fraction surviving the initial screen is unavailable.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, walk transition matrices, p. 36. Vadhan describes walks through local transition
probabilities. The two-branch age-selected residual readout is defined here. -/
noncomputable def tail (a b o : ℝ) (h j : ℕ) :=
  let w := o*(b/a)^h; (a^j+w*b^j)/(1+w)

/-- **A doubled unknown burn-in identifies two geometric branches and their entrance odds.**
Both holding rates in each model are positive, ordered, and below one. Entrance odds
are positive and the first screen age is a positive integer. Read residual survival
at one and two ticks in each selected cohort. Equality identifies the two rates, entrance odds and
screen age, even when the original surviving population size is not known.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, walk transition matrices, p. 36. Vadhan uses transitions to evolve a random walk. The
two-age finite-read calibration for selected excursions is derived here. -/
theorem identify (a b o A B O : ℝ) (h H : ℕ) (left : 0 < a ∧ a < b ∧ b < 1 ∧ 0 < o)
    (right : 0 < A ∧ A < B ∧ B < 1 ∧ 0 < O)
    (age : 0 < h) :
    (∀ j∈[(1:ℕ),2],tail a b o h j=tail A B O H j ∧ tail a b o (h+h) j=tail A B O (H+H) j) ↔
      a=A ∧ b=B ∧ o=O ∧ h=H := by
  obtain ⟨pa,ab,_,po⟩ := left; obtain ⟨pA,AB,_,pO⟩ := right
  constructor
  · intro records
    have obs j hj := (records j hj).1
    have late := (records 1 (by simp)).2
    let t := b/a; let T := B/A; let u := o*t^h; let U := O*T^H
    have pt : 1<t := (one_lt_div pa).mpr ab; have pT : 1<T := (one_lt_div pA).mpr AB
    have pu : 0<u := mul_pos po (pow_pos (lt_trans zero_lt_one pt) _)
    have pU : 0<U := mul_pos pO (pow_pos (lt_trans zero_lt_one pT) _)
    let v := o*t^(h+h); let V := O*T^(H+H)
    have pv : 0<v := mul_pos po (pow_pos (lt_trans zero_lt_one pt) _)
    have pV : 0<V := mul_pos pO (pow_pos (lt_trans zero_lt_one pT) _)
    have chord (a b o : ℝ) (ho : 0<o) : (a^2+o*b^2)/(1+o)=
        (a+b)*((a+o*b)/(1+o))-a*b := by field_simp; ring
    let m := (a+u*b)/(1+u); let n := (a+v*b)/(1+v)
    have m1 : m=(A+U*B)/(1+U) := by simpa [m,u,U,t,T,tail] using obs 1 (by simp)
    have n1 : n=(A+V*B)/(1+V) := by simpa [n,v,V,t,T,tail] using late
    have f := obs 2 (by simp); have g := (records 2 (by simp)).2
    change (a^2+u*b^2)/(1+u)=(A^2+U*B^2)/(1+U) at f
    change (a^2+v*b^2)/(1+v)=(A^2+V*B^2)/(1+V) at g
    rw [chord _ _ _ pu,chord _ _ _ pU,←m1] at f
    rw [chord _ _ _ pv,chord _ _ _ pV,←n1] at g
    change (a+b)*m-a*b=(A+B)*m-A*B at f
    change (a+b)*n-a*b=(A+B)*n-A*B at g
    have diff : m≠n := by
      intro eq; have vbig : u<v := by
        change o*t^h<o*t^(h+h); apply mul_lt_mul_of_pos_left _ po
        exact (pow_right_strictMono₀ pt) (by omega)
      have cross := (div_eq_div_iff (by positivity : 1+u≠0) (by positivity : 1+v≠0)).mp eq
      nlinarith only [cross,mul_pos (sub_pos.mpr vbig) (sub_pos.mpr ab)]
    have sum : a+b=A+B := by apply mul_right_cancel₀ (sub_ne_zero.mpr diff); linear_combination f-g
    have prod : a*b=A*B := by linear_combination m*sum-f
    have roots : (a-A)*(a-B)=0 := by linear_combination a*sum-prod
    have same : a=A ∧ b=B := by rcases mul_eq_zero.mp roots with z|z <;> constructor <;> linarith
    have e := (div_eq_div_iff (by positivity : 1+u≠0) (by positivity : 1+U≠0)).mp m1
    obtain ⟨rfl,rfl⟩ := same
    have odds : u=U := by apply mul_left_cancel₀ (sub_ne_zero.mpr AB.ne'); linear_combination e
    change o*t^h=O*t^H at odds
    have second : o*t^(h+h)=O*t^(H+H) := by
      let v := o*t^(h+h); let V := O*t^(H+H)
      have pv : 0<v := mul_pos po (pow_pos (lt_trans zero_lt_one pt) _)
      have pV : 0<V := mul_pos pO (pow_pos (lt_trans zero_lt_one pt) _)
      have z := (div_eq_div_iff (by positivity : 1+v≠0) (by positivity : 1+V≠0)).mp late
      apply mul_left_cancel₀ (sub_ne_zero.mpr AB.ne'); dsimp only [v,V,pow_one] at z
      linear_combination z
    rw [pow_add,pow_add,←mul_assoc,←mul_assoc,odds] at second
    have eq := (pow_right_strictMono₀ pt).injective (mul_left_cancel₀ pU.ne' second)
    subst H
    exact ⟨rfl,rfl,mul_right_cancel₀ (pow_ne_zero _ (lt_trans zero_lt_one pt).ne') odds,rfl⟩
  · rintro ⟨rfl,rfl,rfl,rfl⟩; exact fun _ _ ↦ ⟨rfl,rfl⟩

end MathlibExt.Probability.DoubleAgeExcursionOdds
