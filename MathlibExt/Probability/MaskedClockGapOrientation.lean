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
# Geometric clock calibration from two tagged short gaps

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, repeated independent finite sampling, pp. 24–25. Vadhan uses independent draws. The
cropped gap observation, direction errors and calibration are proved here.
-/

@[expose] public section
namespace MathlibExt.Probability.MaskedClockGapOrientation

/-- **Direction-tag masses at a given positive geometric gap, up to scale.**
Independent geometric clocks have per-tick failure probabilities $a,b$. At positive gap
$k$, summing over the earlier finish leaves relative masses $a^k,b^k$ for the two directions.
Switch the direction tag with probability $e$. A common multiplier absorbs the earlier-time
sum and the conditioning on seeing one of the retained gaps.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, repeated independent finite sampling, pp. 24–25. Vadhan uses independent repetitions. The
cropped two-clock experiment and direction errors are defined here. -/
def tags (a b e : ℝ) (k : ℕ) := ((1-e)*a^k+e*b^k,e*a^k+(1-e)*b^k)

/-- **Gaps one and two calibrate ordered clocks without the discarded fraction.**
Suppose the two positive failure probabilities differ and the tag is right more often than
wrong. A comparison table may have a different unknown common scale. Agreement of both
direction masses at both retained gaps forces the two failure probabilities, the tag error
and the common scale to agree. In contrast, equal clock rates erase all information about
the direction error. The signed increment ratio gives the sum of the failure probabilities.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, repeated independent finite sampling, pp. 24–25. Vadhan studies independent finite
observations. The two-short-gap inverse and its equal-rate obstruction are proved here. -/
theorem calibrate (a b e : ℝ) (pa : 0 < a) (pb : 0 < b) (ne : a ≠ b) (tag : e < 1 / 2) :
    let T := tags a b e; let s := fun v : ℝ × ℝ ↦ v.1+v.2; let d := fun v : ℝ × ℝ ↦ v.1-v.2
    d (T 2)/d (T 1)=a+b ∧ s (T 2)/s (T 1)=(a^2+b^2)/(a+b) ∧
      (∀ x y f c : ℝ,f < 1/2 → 0 < c →
        (∀ k,k=1 ∨ k=2 → (tags x y f k).1=c*(T k).1 ∧ (tags x y f k).2=c*(T k).2) →
        x=a ∧ y=b ∧ f=e ∧ c=1) ∧ ∀ u f g k,tags u u f k=tags u u g k := by
  intro T s d
  have S (a b e : ℝ) k : s (tags a b e k)=a^k+b^k := by dsimp [s,tags]; ring
  have D (a b e : ℝ) k : d (tags a b e k)=(1-2*e)*(a^k-b^k) := by dsimp [d,tags]; ring
  have h : d (T 1)≠0 := by
    dsimp only [T]; rw [D,pow_one,pow_one]
    exact mul_ne_zero (by linarith) (sub_ne_zero.mpr ne)
  have ratio (x y f : ℝ) : d (tags x y f 2)=(x+y)*d (tags x y f 1) := by rw [D,D]; ring
  refine ⟨(div_eq_iff h).mpr (ratio ..),?_,?_,?_⟩
  · dsimp only [T]; simp only [S,pow_one]
  · intro x y f c good pc obs
    have d1 k (l : k=1 ∨ k=2) : d (tags x y f k)=c*d (T k) := by
      obtain ⟨u,v⟩ := obs k l; dsimp only [d]; rw [u,v]; ring
    have s1 k (l : k=1 ∨ k=2) : s (tags x y f k)=c*s (T k) := by
      obtain ⟨u,v⟩ := obs k l; dsimp only [s]; rw [u,v]; ring
    have rr := ratio x y f; rw [d1 _ (Or.inr rfl),d1 _ (Or.inl rfl),ratio] at rr
    have xy : x+y=a+b := by apply mul_right_cancel₀ (mul_ne_zero pc.ne' h); linear_combination -rr
    have one := s1 1 (Or.inl rfl); dsimp only [T] at one; simp only [S,pow_one] at one
    rw [xy] at one; have scale : c=1 := by
      apply mul_right_cancel₀ (add_pos pa pb).ne'; simpa using one.symm
    subst c; have two := s1 2 (Or.inr rfl); dsimp only [T] at two; rw [S,S,one_mul] at two
    have sub : y=a+b-x := by linarith only [xy]
    rw [sub] at two
    have prod : (x-a)*(x-b)=0 := by linear_combination two/2
    have orient := d1 1 (Or.inl rfl); dsimp only [T] at orient
    simp only [D,pow_one,one_mul] at orient
    have xa : x=a := by
      rcases mul_eq_zero.mp prod with v|v; · exact sub_eq_zero.mp v
      have xb := sub_eq_zero.mp v; have ya : y=a := by linarith only [xy,xb]
      rw [xb,ya] at orient
      have impossible : (1-2*f+(1-2*e))*(a-b)=0 := by linear_combination -orient
      exact ((mul_ne_zero (by linarith) (sub_ne_zero.mpr ne)) impossible).elim
    have yb : y=b := by linarith only [xy,xa]
    rw [xa,yb] at orient
    have fe := mul_right_cancel₀ (sub_ne_zero.mpr ne) orient
    exact ⟨xa,yb,by linarith only [fe],rfl⟩
  · intro u f g k; apply Prod.ext <;> dsimp [tags] <;> ring

end MathlibExt.Probability.MaskedClockGapOrientation
