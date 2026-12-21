/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-!
# Inversion of two dependent completion clocks

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.2–2.2.3, one-sided trials and repetition, pp. 19–23. Vadhan discusses repeated one-sided
trials. The joint completion observation and its three-horizon inversion are proved here.
-/

@[expose] public section
namespace MathlibExt.Probability.PairedCompletionClockInversion

/-- **Both flags have appeared.** In iid paired trials let $a,b$ be the marginal
miss probabilities and $c$ the probability of a joint miss. After $n$ trials the two
missing-flag events have probabilities $a^n,b^n$ and their intersection has mass $c^n$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.2–2.2.3, one-sided trials and repetition, pp. 19–23. Vadhan repeats randomized decisions
independently. This completion clock allows dependent flags within each trial. -/
noncomputable def doneBy (a b c : ℝ) (n : ℕ) := 1-a^n-b^n+c^n

/-- **Three horizons identify a nondegenerate paired completion clock.** Suppose the
joint miss rate is strictly below each marginal miss rate, so either flag can appear
without the other. Failures to finish by trials one, two and three determine the joint
miss rate and the ordered pair of marginal miss rates, sorted increasingly. Consequently
they determine the entire completion curve. If one marginal equals the joint miss rate,
the curve loses the corresponding clock altogether. The polynomial identities only need
the strict inequalities; interpreting the inputs as probabilities requires a joint law.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.2–2.2.3, one-sided trials and repetition, pp. 19–23. Vadhan analyzes independent repetitions
of trials. The inversion of paired completion observations and its degenerate boundary are proved
here. -/
theorem recover (a b c : ℝ) (ha : c < a) (hb : c < b) :
    let d := fun n ↦ 1-doneBy a b c n
    let k := (d 1^2-d 2)/2
    let s := (d 1^3-d 3)/(3*k); let j := s-d 1; let p := k+d 1*j
    let r := Real.sqrt (s^2-4*p)
    0<k ∧ j=c ∧ (s-r)/2=min a b ∧ (s+r)/2=max a b ∧
      (∀ x y z : ℝ,z<x → z<y → (∀ n ∈ ({1,2,3} : Finset ℕ),doneBy x y z n=doneBy a b c n) →
        z=c ∧ (x=a ∧ y=b ∨ x=b ∧ y=a)) ∧
      ∀ n,doneBy c b c n=1-b^n ∧ doneBy a c c n=1-a^n := by
  intro d k s j p r
  have K : k=(a-c)*(b-c) := by dsimp [k,d,doneBy]; ring
  have kp : 0<k := K ▸ mul_pos (sub_pos.mpr ha) (sub_pos.mpr hb)
  have eqS : s=a+b := by
    dsimp only [s]; apply (div_eq_iff (mul_pos (by norm_num) kp).ne').mpr
    rw [K]; dsimp [d,doneBy]; ring
  have eqJ : j=c := by dsimp only [j]; rw [eqS]; dsimp [d,doneBy]; ring
  have eqP : p=a*b := by dsimp only [p]; rw [K,eqJ]; dsimp [d,doneBy]; ring
  have root : r=|a-b| := by
    dsimp only [r]; rw [eqS,eqP,show (a+b)^2-4*(a*b)=(a-b)^2 by ring,Real.sqrt_sq_eq_abs]
  refine ⟨kp,eqJ,?_,?_,?_,?_⟩
  · rw [eqS,root]; cases le_total a b with
    | inl h => rw [min_eq_left h,abs_of_nonpos (sub_nonpos.mpr h)]; ring
    | inr h => rw [min_eq_right h,abs_of_nonneg (sub_nonneg.mpr h)]; ring
  · rw [eqS,root]; cases le_total a b with
    | inl h => rw [max_eq_right h,abs_of_nonpos (sub_nonpos.mpr h)]; ring
    | inr h => rw [max_eq_left h,abs_of_nonneg (sub_nonneg.mpr h)]; ring
  · intro x y z _ _ eq
    have e n (hn : n ∈ ({1,2,3} : Finset ℕ)) : d n=x^n+y^n-z^n := by
      dsimp only [d]; rw [← eq n hn]; dsimp [doneBy]; ring
    have e1 := e 1 (by decide); have e2 := e 2 (by decide); have e3 := e 3 (by decide)
    have xx : k=(x-z)*(y-z) := by dsimp only [k]; rw [e1,e2]; ring
    have ss : s=x+y := by
      dsimp only [s]; apply (div_eq_iff (mul_pos (by norm_num) kp).ne').mpr
      rw [xx,e1,e3]; ring
    have zz : z=c := by dsimp [j] at eqJ; rw [ss,e1] at eqJ; linarith
    have pp : p=x*y := by dsimp only [p]; rw [eqJ,← zz,xx,e1]; ring
    have fac : (x-a)*(x-b)=0 := by linear_combination x*(ss.symm.trans eqS)-(pp.symm.trans eqP)
    rcases mul_eq_zero.mp fac with h|h
    · exact ⟨zz,Or.inl ⟨by linarith,by linarith⟩⟩
    · exact ⟨zz,Or.inr ⟨by linarith,by linarith⟩⟩
  · intro n; dsimp [doneBy]; constructor <;> ring

end MathlibExt.Probability.PairedCompletionClockInversion
