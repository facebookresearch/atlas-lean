/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Optimal unbiased correction of a noisy oracle bit

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, Computational Problem 2.23 and Algorithm 2.24, p. 24; §3.5.4, Lemma 3.27, p. 68. Vadhan
estimates the average of directly queried scores. The noisy-response correction and its
fixed-prior quadratic risk optimum are derived for a supplied channel here.
-/

@[expose] public section
namespace MathlibExt.Probability.BinaryObservationCalibratedScore
open Finset
variable {Y : Type*} [Fintype Y]

/-- **Response mass and signed sensitivity.** For an interior bit-one prior, mix the two
finite response laws. Replacing the zero-bit law by the one-bit law changes each response
mass by their difference. The statistic below divides that signed change by the prior mass
of the response; it is centered under the prior mixture.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, Computational Problem 2.23 and Algorithm 2.24, p. 24; §3.5.4, Lemma 3.27, p. 68. The book
observes oracle values directly. This contrast instead uses a supplied binary response channel.
-/
noncomputable def mix (p q : Y → ℝ) (t : ℝ) (y : Y) := (1-t)*p y+t*q y

/-- **Response information and optimal score.** Sum the squared row differences divided
by the response masses. For positive information, scale the likelihood contrast by its
reciprocal and shift by the bit-one prior. This score need not lie between zero and one:
it corrects a noisy observation rather than predicting by a posterior probability.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, Computational Problem 2.23 and Algorithm 2.24, p. 24; §3.5.4, Lemma 3.27, p. 68. Vadhan
estimates bounded oracle means by averaging. The score derived here is constrained to remain
unbiased for each latent bit. -/
noncomputable def info (p q : Y → ℝ) (t : ℝ) := ∑ y,(q y-p y)^2/mix p q t y

/-- **Exact price of deviating from the optimal calibrated score.** For normalized
finite response laws with strictly positive mixture masses and positive information, the
specified score has row means zero and one. At the chosen prior, its squared risk for the
latent bit is $1/I-t(1-t)$. Any other score with both calibration constraints has excess
risk precisely its mean squared difference from this score under the response mixture.
Thus equality forces identical scores on all responses. The arithmetic also works for
signed normalized rows with positive mixture masses; probabilities require nonnegative rows
and an interior prior.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, Computational Problem 2.23 and Algorithm 2.24, p. 24; §3.5.4, Lemma 3.27, p. 68. Vadhan
uses variance about a mean to analyze sampling. This optimal two-row inverse correction and
excess risk calculation are derived here. -/
theorem projection (p q : Y → ℝ) (t : ℝ) (sp : ∑ y, p y = 1) (sq : ∑ y, q y = 1)
    (mass : ∀ y, 0 < mix p q t y) (pi : 0 < info p q t) :
    let z := fun y ↦ t+(q y-p y)/(mix p q t y*info p q t)
    let risk := fun a : Y → ℝ ↦ (1-t)*(∑ y,p y*(a y)^2)+t*(∑ y,q y*(a y-1)^2)
    (∑ y,p y*z y)=0 ∧ (∑ y,q y*z y)=1 ∧ risk z=1/info p q t-t*(1-t) ∧
      ∀ a,(∑ y,p y*a y)=0 → (∑ y,q y*a y)=1 → risk a-risk z=∑ y,mix p q t y*(a y-z y)^2 := by
  intro z risk
  let m := mix p q t; let d := fun y ↦ q y-p y; let I := info p q t
  have md y : m y*z y=t*m y+d y/I := by dsimp [m,z,d,I]; field_simp [(mass y).ne',pi.ne']
  have dz y : d y*z y=t*d y+(d y)^2/m y/I := by dsimp [z,m,d,I]; ring
  have ms : ∑ y,m y=1 := by dsimp [m,mix]; rw [sum_add_distrib,← mul_sum,← mul_sum,sp,sq]; ring
  have ds : ∑ y,d y=0 := by dsimp [d]; rw [sum_sub_distrib,sp,sq]; ring
  have m1 : (∑ y,m y*z y)=t := by simp_rw [md,sum_add_distrib,← mul_sum,← sum_div,ms,ds]; ring
  have d1 : (∑ y,d y*z y)=1 := by
    simp_rw [dz,sum_add_distrib,← mul_sum,ds,← sum_div]
    change t*0+I/I=1; simp [I,pi.ne']
  have p1 : (∑ y,p y*z y)=0 := by
    have e y : p y*z y=m y*z y-t*(d y*z y) := by dsimp [m,mix,d]; ring
    simp_rw [e,sum_sub_distrib,← mul_sum,m1,d1]; ring
  have q1 : (∑ y,q y*z y)=1 := by
    have e y : q y*z y=d y*z y+p y*z y := by dsimp [d]; ring
    simp_rw [e,sum_add_distrib,d1,p1]; ring
  have red (a : Y → ℝ) (h : (∑ y,q y*a y)=1) : risk a=(∑ y,m y*(a y)^2)-t := by
    have ex y : q y*(a y-1)^2=q y*(a y)^2-2*(q y*a y)+q y := by ring
    dsimp [risk,m,mix]
    simp_rw [ex,sum_add_distrib,sum_sub_distrib,← mul_sum,h,sq,add_mul,sum_add_distrib,
      mul_assoc,← mul_sum]; ring
  have second : (∑ y,m y*(z y)^2)=t*t+1/I := by
    have term y : m y*(z y)^2=t*(m y*z y)+(d y*z y)/I := by
      calc _ = (m y*z y)*z y := by ring
           _ = _ := by conv_lhs => rw [md]
                       ring
    simp_rw [term,sum_add_distrib,← mul_sum,← sum_div,m1,d1]
  refine ⟨p1,q1,by rw [red z q1,second]; dsimp [I]; ring,?_⟩
  intro a ha hb; rw [red a hb,red z q1]; let u := fun y ↦ a y-z y
  have pm : (∑ y,p y*u y)=0 := by dsimp [u]; simp_rw [mul_sub,sum_sub_distrib,ha,p1]; ring
  have qm : (∑ y,q y*u y)=0 := by dsimp [u]; simp_rw [mul_sub,sum_sub_distrib,hb,q1]; ring
  have o : (∑ y,(m y*z y)*u y)=0 := by
    have term y : (m y*z y)*u y=(t*(1-t)-1/I)*(p y*u y)+(t*t+1/I)*(q y*u y) := by
      rw [md]; dsimp [m,mix,d]; ring
    simp_rw [term,sum_add_distrib,← mul_sum,pm,qm]; ring
  have ex y : m y*(a y)^2-m y*(z y)^2=m y*(a y-z y)^2+2*((m y*z y)*u y) := by dsimp [u]; ring
  rw [show (∑ y,m y*(a y)^2)-t-((∑ y,m y*(z y)^2)-t)=(∑ y,m y*(a y)^2)-(∑ y,m y*(z y)^2) by ring,
    ← sum_sub_distrib]; simp_rw [ex,sum_add_distrib,← mul_sum,o]; ring

end MathlibExt.Probability.BinaryObservationCalibratedScore
