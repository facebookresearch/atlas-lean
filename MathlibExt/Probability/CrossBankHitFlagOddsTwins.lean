/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Cross-bank agreement selection and normalization

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, address tests, p. 67. Vadhan tests table membership at a named address. This independent
hit-flag agreement cohort and its two-bank inversion are derived here.
-/

@[expose] public section
namespace MathlibExt.Probability.CrossBankHitFlagOddsTwins

/-- **Total label probability in terms of the four positive hit odds.** Two labels
belong to each of two banks. When two independent draws are tested for a left
and a right label respectively and one retains only equal hit flags, the odds
of two hits against two misses are the product of the corresponding label odds.
A common multiplier on one bank and its reciprocal on the other therefore leave
all four pair registers unchanged. The total probability need not be unchanged.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, address tests, p. 67. Vadhan discusses tests of named addresses. The two-bank hit-flag
cohort and normalization constraint are defined here. -/
noncomputable def mass (a b c d : ℝ) := a/(1+a)+b/(1+b)+c/(1+c)+d/(1+d)

private theorem polynomial (a b c d : ℝ) (pos : 0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d) :
    mass a b c d=1 ↔ a*b+c*d+(a+b)*(c+d)+2*a*b*(c+d)+2*c*d*(a+b)+3*a*b*c*d=1 := by
  dsimp [mass]; have A : 0<1+a := by linarith [pos.1]
  have B : 0<1+b := by linarith [pos.2.1]
  have C : 0<1+c := by linarith [pos.2.2.1]
  have D : 0<1+d := by linarith [pos.2.2.2]
  field_simp; constructor <;> intro h <;> linear_combination h

/-- **The normalized cross-bank odds fiber consists of the original scale and one root.**
Let $a,b,c,d$ be the four reference odds, with probabilities summing to one. All
positive fits to its four pair readings arise by rescaling by $s$ on the left
and by $1/s$ on the right. Exactly $s=1$ and $s=z$ normalize, where $z$ is the
unique positive zero of the explicit strictly increasing test below. The sign
of that test at one decides which side contains the second fit, including exact
coalescence. Nothing requires the two reference odds in a bank to be equal.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, address tests, p. 67. Vadhan describes an address membership test. The two-bank
matching-flag selection and its normalized two-root classification are derived here. -/
theorem twins (a b c d : ℝ) (pa : 0 < a) (pb : 0 < b) (pc : 0 < c) (pd : 0 < d)
    (unit : mass a b c d = 1) :
    let A := a*b; let B := 2*a*b*(c+d); let C := 2*c*d*(a+b); let D := c*d
    let J := fun s : ℝ ↦ A*(s+1)+B-(C+D)/s-D/s^2
    ∃ z>0,J z=0 ∧ (∀ s>0,J s=0 → s=z) ∧ (z<1 ↔ 0<J 1) ∧ (z=1 ↔ J 1=0) ∧
      ∀ u v w t : ℝ,0<u → 0<v → 0<w → 0<t →
        ((mass u v w t=1 ∧ u*w=a*c ∧ u*t=a*d ∧ v*w=b*c ∧ v*t=b*d) ↔
          ∃ s>0,(s=1 ∨ s=z) ∧ u=s*a ∧ v=s*b ∧ w=c/s ∧ t=d/s) := by
  intro A B C D J; have pA : 0<A := mul_pos pa pb; have pB : 0<B := by dsimp [B]; positivity
  have pC : 0<C := by dsimp [C]; positivity
  have pD : 0<D := mul_pos pc pd
  let K := fun s : ℝ ↦ A*s^3+(A+B)*s^2-(C+D)*s-D
  have clear s (h : 0<s) : J s*s^2=K s := by dsimp [J,K]; field_simp; ring
  have mono (s t : ℝ) (ps : 0<s) (st : s < t) : J s<J t := by
    have one := div_le_div_of_nonneg_left (add_pos pC pD).le ps st.le
    have two := div_le_div_of_nonneg_left pD.le (sq_pos_of_pos ps) (pow_le_pow_left₀ ps.le st.le 2)
    dsimp only [J]; nlinarith only [one,two,mul_pos pA (sub_pos.mpr st)]
  let M := 1+(C+2*D)/A
  have big : 1 < M := by
    dsimp [M]
    linarith only [div_pos (by linarith only [pC,pD] : 0<C+2*D) pA]
  have pm := zero_lt_one.trans big
  have jm : 0<J M := by
    have cm := div_le_div_of_nonneg_left (add_pos pC pD).le zero_lt_one big.le
    have dm := div_le_div_of_nonneg_left pD.le zero_lt_one
      (show 1≤M^2 by nlinarith only [sq_nonneg (M-1),big])
    have eq : M*A=A+C+2*D := by dsimp [M]; field_simp; ring
    dsimp only [J]; nlinarith only [cm,dm,eq,pA,pB]
  have hi : 0≤K M := (clear M pm) ▸ (mul_nonneg jm.le (sq_nonneg M))
  have cont : Continuous K := by dsimp [K]; fun_prop
  obtain ⟨z,box,zero⟩ := intermediate_value_Icc pm.le cont.continuousOn
    (show 0∈Set.Icc (K 0) (K M) by exact ⟨by dsimp [K]; linarith only [pD],hi⟩)
  have pz := lt_of_le_of_ne box.1 (fun h ↦ by
    rw [←h] at zero; dsimp [K] at zero; linarith only [zero,pD])
  have root := (mul_eq_zero.mp ((clear z pz).trans zero)).resolve_right (pow_ne_zero 2 pz.ne')
  have uniq s (ps : 0<s) (e : J s=0) : s=z := by
    rcases lt_trichotomy s z with l|l|l
    · have t := mono s z ps l; linarith only [e,root,t]
    · exact l
    · have t := mono z s pz l; linarith only [e,root,t]
  have norm s (ps : 0<s) : mass (s*a) (s*b) (c/s) (d/s)=1 ↔ s=1 ∨ s=z := by
    have init := (polynomial a b c d ⟨pa,pb,pc,pd⟩).mp unit
    rw [polynomial _ _ _ _ ⟨by positivity,by positivity,by positivity,by positivity⟩]
    have diff : s*a*(s*b)+c/s*(d/s)+(s*a+s*b)*(c/s+d/s)+2*(s*a)*(s*b)*(c/s+d/s)+
        2*(c/s)*(d/s)*(s*a+s*b)+3*(s*a)*(s*b)*(c/s)*(d/s)-1=(s-1)*J s := by
      dsimp only [J,A,B,C,D]; field_simp [ps.ne']; linear_combination s^2*init
    constructor
    · intro h; have e : (s-1)*J s=0 := by linarith only [diff,h]
      exact (mul_eq_zero.mp e).imp sub_eq_zero.mp (uniq s ps)
    · rintro (rfl|rfl) <;> simp [root] at diff <;> linarith only [diff]
  refine ⟨z,pz,root,uniq,?_,⟨fun e ↦ e ▸ root,fun h ↦ (uniq 1 zero_lt_one h).symm⟩,?_⟩
  · constructor
    · intro h; have t := mono z 1 pz h; linarith only [root,t]
    · intro h; by_contra! ne; rcases ne.eq_or_lt with e|l
      · rw [e,root] at h; exact h.false
      · have t := mono 1 z zero_lt_one l; linarith only [root,t,h]
  · intro u v w t pu _ pw _; constructor
    · rintro ⟨mass,l,r,o,_⟩; let s := u/a; have ps : 0<s := div_pos pu pa
      have ea : s*a=u := div_mul_cancel₀ _ pa.ne'
      have ew : w=c/s := (eq_div_iff ps.ne').mpr
        (by dsimp [s]; field_simp; linear_combination l)
      have et : t=d/s := (eq_div_iff ps.ne').mpr (by dsimp [s]; field_simp; linear_combination r)
      have eb : v=s*b := by
        apply mul_right_cancel₀ pw.ne'; rw [ew]; field_simp [ps.ne'] at o ⊢
        rw [ew] at o; field_simp [ps.ne'] at o; linear_combination o
      rw [←ea,eb,ew,et] at mass; exact ⟨s,ps,(norm s ps).mp mass,ea.symm,eb,ew,et⟩
    · rintro ⟨s,ps,h,rfl,rfl,rfl,rfl⟩; refine ⟨(norm s ps).mpr h,?_⟩; field_simp; simp

end MathlibExt.Probability.CrossBankHitFlagOddsTwins
