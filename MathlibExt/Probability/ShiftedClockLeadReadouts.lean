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
# A delayed start for censored geometric clock gaps

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, independent repetitions, pp. 24–25. Vadhan uses independent repeated draws. The signed-gap
observables and their shifted-arm calibration are proved here.
-/

@[expose] public section
namespace MathlibExt.Probability.ShiftedClockLeadReadouts

/-- **Six signed-gap readings for two independent geometric waiting times.** At positive
gaps one and two the mass is proportional to successive powers of the first survival rate;
at negative gaps it uses the second. Separate winner gains include the common zero-gap
factor. Lag efficiencies are shared across directions and arms. Delaying the first clock
by one tick changes the positive exponent at gap two to one and the negative exponent to
three. A common exposure multiplier is allowed for this delayed arm.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, independent repetitions, pp. 24–25. Vadhan analyzes independent repeated trials. The
two-arm timing experiment and its recorded masses are defined here. -/
def readings (r s a b u v h : ℝ) :=
  (u*a*r,u*b*s,v*a*r^2,v*b*s^2,h*v*a*r,h*v*b*s^3)

/-- **Opposite signed gaps and a head start separate both clock rates.** Assume strictly
positive survival rates, winner gains, lag efficiencies and relative exposure. The rates
are interior in the geometric-clock interpretation. Equality of the six readings is
equivalent to identical rates and exposure, with one common positive factor multiplying
both winner gains and dividing both lag efficiencies. No common scale for the two
observation arms, nor equality between winner gains, is needed in advance.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, independent repetitions, pp. 24–25. Vadhan uses independent trials. The shifted-arm
design and the residual gain-efficiency ambiguity are derived here. -/
theorem fibers (r s a b u v h R S A B U V H : ℝ)
    (pos : 0 < r ∧ 0 < s ∧ 0 < a ∧ 0 < b ∧ 0 < u ∧ 0 < v ∧ 0 < h)
    (alt : 0 < R ∧ 0 < S ∧ 0 < A ∧ 0 < B ∧ 0 < U ∧ 0 < V ∧ 0 < H) :
    readings r s a b u v h=readings R S A B U V H ↔
      R=r ∧ S=s ∧ H=h ∧ ∃ k : ℝ,0 < k ∧ A=k*a ∧ B=k*b ∧ k*U=u ∧ k*V=v := by
  obtain ⟨pr,ps,pa,pb,pu,pv,ph⟩ := pos; obtain ⟨pR,pS,pA,pB,pU,pV,pH⟩ := alt
  simp only [readings,Prod.mk.injEq]; constructor
  · rintro ⟨a₁,b₁,a₂,b₂,x,y⟩
    have ratio : r/s=R/S := by
      calc r/s=(v*a*r^2*(u*b*s))/(v*b*s^2*(u*a*r)) := by field_simp
           _ = _ := by rw [a₁,b₁,a₂,b₂]; field_simp
    have rd : h/r=H/R := by
      calc h/r=(h*v*a*r)/(v*a*r^2) := by field_simp
           _ = _ := by rw [a₂,x]; field_simp
    have sd : h*s=H*S := by
      calc h*s=(h*v*b*s^3)/(v*b*s^2) := by field_simp
           _ = _ := by rw [b₂,y]; field_simp
    rw [div_eq_div_iff ps.ne' pS.ne'] at ratio; rw [div_eq_div_iff pr.ne' pR.ne'] at rd
    have product : r*s=R*S := by apply mul_left_cancel₀ ph.ne'; linear_combination r*sd-S*rd
    have sq : r^2=R^2 := by apply mul_right_cancel₀ ps.ne'; linear_combination r*product+R*ratio
    have eq : r=R := by nlinarith only [sq,pr,pR]
    subst R; have eq' : S=s := by apply mul_left_cancel₀ pr.ne'; linear_combination ratio
    subst S; have hh : H=h := by apply mul_right_cancel₀ pr.ne'; linear_combination -rd
    subst H; let k := A/a; have pk : 0 < k := div_pos pA pa
    have ka : A=k*a := (div_mul_cancel₀ A pa.ne').symm
    have ku : k*U=u := by
      apply mul_right_cancel₀ (mul_pos pa pr).ne'; rw [ka] at a₁; linear_combination -a₁
    have kv : k*V=v := by
      apply mul_right_cancel₀ (mul_pos pa (pow_pos pr 2)).ne'
      rw [ka] at a₂; linear_combination -a₂
    have kb : B=k*b := by apply mul_left_cancel₀ (mul_pos pU ps).ne'; linear_combination -b₁-b*s*ku
    exact ⟨rfl,rfl,rfl,k,pk,ka,kb,ku,kv⟩
  · rintro ⟨rfl,rfl,rfl,k,_,rfl,rfl,ku,kv⟩; rw [← ku,← kv]
    exact ⟨by ring,by ring,by ring,by ring,by ring,by ring⟩

end MathlibExt.Probability.ShiftedClockLeadReadouts
