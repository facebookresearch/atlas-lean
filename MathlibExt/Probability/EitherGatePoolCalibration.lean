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
# Calibrating mixed all-success and any-success readouts

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.2–2.2.3, error reduction by repetition, pp. 19–23. Vadhan uses repeated randomized trials for
error reduction. The mixed-gate observation experiment and the five-reading calibration are proved
here.
-/

@[expose] public section
namespace MathlibExt.Probability.EitherGatePoolCalibration

/-- **Pool-size readout with both an all-success and an any-success branch.**
Within each pool the bits are independent with success rate $p$. Add a fixed baseline
to a positive gain times each branch probability. The gains absorb both the mixing
weight and the reporting amplitude, so need not sum to one in the algebraic model.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.2–2.2.3, error reduction by repetition, pp. 19–23. Vadhan uses independent repetitions of a
decision. This mixed-gate readout model is defined here. -/
def level (p a b c : ℝ) (n : ℕ) := c+a*p^n+b*(1-(1-p)^n)

private def delta (p a b : ℝ) (n : ℕ) := -a*(1-p)*p^n+b*p*(1-p)^n

private theorem step (p a b c : ℝ) (n : ℕ) : level p a b c (n+1)-level p a b c n=delta p a b n := by
  simp only [level,delta,pow_succ]; ring

private theorem recurrence (p a b : ℝ) (n : ℕ) : delta p a b (n+2)=
    delta p a b (n+1)-p*(1-p)*delta p a b n := by simp only [delta,pow_succ]; ring

/-- **Five pool sizes resolve the bias orientation and both gate amplitudes.**
For a strictly interior reference bias other than one half, positive reference gains
and a positive comparison any-success gain, equal reports at sizes one through five
identify the bias, all-success gain, any-success gain and baseline. Four sizes can fail
even with positive baselines and total span below one. The example has its first two
pool readings equal but the next increment is nonzero.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.2–2.2.3, error reduction by repetition, pp. 19–23. Vadhan discusses reduction of error
through repeated tests. The mixed-gate finite-size inverse and its short-panel ambiguity are
proved here. -/
theorem five (p a b c P A B C : ℝ) (hp : 0 < p ∧ p < 1) (half : p ≠ 1 / 2)
    (pa : 0 < a) (pb : 0 < b) (pB : 0 < B) :
    ((∀ j : Fin 5,level p a b c (j.val+1)=level P A B C (j.val+1)) ↔
      p=P ∧ a=A ∧ b=B ∧ c=C) ∧
      ∀ j : Fin 4,level (1/4) (64/256) (64/256) (1/4) (j.val+1)=
        level (1/3) (81/256) (81/256) (42/256) (j.val+1) := by
  refine ⟨?_,fun j ↦ by fin_cases j <;> norm_num [level]⟩; constructor
  · intro fit
    have d (n : ℕ) (lo : 1≤n) (hi : n≤4) : delta p a b n=delta P A B n := by
      have h := fit ⟨n-1,by omega⟩; have k := fit ⟨n,by omega⟩
      change level p a b c (n-1+1)=level P A B C (n-1+1) at h
      rw [Nat.sub_add_cancel lo] at h; rw [← step p a b c,← step P A B C,h,k]
    have det : delta p a b 1*delta p a b 3-(delta p a b 2)^2≠0 := by
      have id : delta p a b 1*delta p a b 3-(delta p a b 2)^2=
          -(a*b)*(p*(1-p))^2*(2*p-1)^2 := by dsimp [delta]; ring
      rw [id]; exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (mul_ne_zero pa.ne' pb.ne'))
        (pow_ne_zero _ (mul_ne_zero hp.1.ne' (sub_pos.mpr hp.2).ne')))
        (pow_ne_zero _ (by intro h; apply half; linarith))
    have common n (lo : 1≤n) (hi : n≤2) : (p*(1-p)-P*(1-P))*delta p a b n=0 := by
      have h := recurrence P A B n
      rw [← d n lo (by omega),← d (n+1) (by omega) (by omega),← d (n+2) (by omega) (by omega)] at h
      linear_combination recurrence p a b n-h
    have r : p*(1-p)=P*(1-P) := by
      by_contra ne
      have x :=
        (mul_eq_zero.mp (common 1 (by decide) (by decide))).resolve_left (sub_ne_zero.mpr ne)
      have y :=
        (mul_eq_zero.mp (common 2 (by decide) (by decide))).resolve_left (sub_ne_zero.mpr ne)
      apply det; rw [x,y]; ring
    have z : (p-P)*(p-(1-P))=0 := by linear_combination -r
    have pneq : 2*p-1 ≠ 0 := by intro h; apply half; linarith
    have coeff (s t : ℝ) (e : s*p+t*(1-p)=0) (f : s*p^2+t*(1-p)^2=0) : s=0 ∧ t=0 := by
      have u : s=0 := by
        apply mul_right_cancel₀ (mul_ne_zero hp.1.ne' pneq); linear_combination f-(1-p)*e
      rw [u,zero_mul,zero_add] at e
      exact ⟨u,(mul_eq_zero.mp e).resolve_right (sub_pos.mpr hp.2).ne'⟩
    have l := d 1 (by decide) (by decide); have h := d 2 (by decide) (by decide)
    dsimp only [delta] at l h
    rcases mul_eq_zero.mp z with x|x
    · have pq := sub_eq_zero.mp x; subst P
      obtain ⟨s,t⟩ := coeff ((A-a)*(1-p)) ((b-B)*p)
        (by linear_combination l) (by linear_combination h)
      have y := sub_eq_zero.mp ((mul_eq_zero.mp s).resolve_right (sub_pos.mpr hp.2).ne')
      have v := sub_eq_zero.mp ((mul_eq_zero.mp t).resolve_right hp.1.ne'); subst A; subst B
      exact ⟨rfl,rfl,rfl,by have first := fit 0; dsimp [level] at first; linarith⟩
    · have pq : P=1-p := by linear_combination x
      rw [pq] at l h
      obtain ⟨s,_⟩ := coeff (-(a+B)*(1-p)) ((b+A)*p)
        (by linear_combination l) (by linear_combination h)
      exact (mul_ne_zero (neg_ne_zero.mpr (add_pos pa pB).ne') (sub_pos.mpr hp.2).ne' s).elim
  · rintro ⟨rfl,rfl,rfl,rfl⟩ _; rfl

end MathlibExt.Probability.EitherGatePoolCalibration
