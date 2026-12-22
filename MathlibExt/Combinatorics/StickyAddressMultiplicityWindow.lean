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
# Sticky repeat levels with hidden address multiplicities

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, static bucket hashing, p. 67. Vadhan discusses static address buckets. The mixed
copy-and-redraw observations and finite integer multiplicity window are derived here.
-/

@[expose] public section
namespace MathlibExt.Combinatorics.StickyAddressMultiplicityWindow

/-- **Compatibility equations for two unlabeled repeat-rate groups of address buckets.**
Group sizes are $m,k$. The faster group has stationary mass $w$ and the rest has
mass $1-w$. Within a group all buckets have the same mass. With probability $r$
copy the current address; otherwise draw independently from the stationary law.
The two named levels of repeat probability are $s,t$, respectively.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, static bucket hashing, p. 67. Vadhan considers static hashing into buckets. These
two-level copy-or-redraw compatibility equations are defined here. -/
def fits (s t w : ℝ) (m k : ℕ) (r : ℝ) :=
  0<m ∧ 0<k ∧ 0≤r ∧ r<s ∧ (m:ℝ)*(s-r)=(1-w)*(1-r) ∧ (k:ℝ)*(t-r)=w*(1-r)

/-- **An explicit half-open multiplicity window lists every compatible directory.**
Suppose $0<s<t<1$ and $0<w<1$. The fast group size lies between $w/t$ inclusive
and $w(1-s)/(t-s)$ exclusive. For each integer in this window both the slower
multiplicity and the common copy probability are forced by the displayed formulas.
There is a fit exactly when the slower formula is a positive integer. No total
population size or common copy probability is assumed known.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, static bucket hashing, p. 67. Vadhan discusses address collisions. The finite integer
search window and exact reconstruction under sticky repeat reports are proved here. -/
theorem classify (s t w : ℝ) (level : 0 < s ∧ s < t ∧ t < 1) (mass : 0 < w ∧ w < 1)
    (m k : ℕ) (r : ℝ) :
    let D := w*(1-s)-(k:ℝ)*(t-s); let slow := (1-w)*k*(1-t)/D
    let copy := ((k:ℝ)*t-w)/(k-w)
    (fits s t w m k r ↔ w/t≤(k:ℝ) ∧ (k:ℝ)<w*(1-s)/(t-s) ∧ (m:ℝ)=slow ∧ r=copy) ∧
      ((∃ M : ℕ,∃ R,fits s t w M k R) ↔
        w/t≤(k:ℝ) ∧ (k:ℝ)<w*(1-s)/(t-s) ∧ ∃ M : ℕ,0<M ∧ (M:ℝ)=slow) := by
  intro D slow copy; obtain ⟨ps,st,tt⟩ := level; obtain ⟨pw,lw⟩ := mass; have pt := ps.trans st
  have equiv (M : ℕ) R : fits s t w M k R ↔ w/t≤(k:ℝ) ∧ (k:ℝ)<w*(1-s)/(t-s) ∧
      (M:ℝ)=slow ∧ R=copy := by
    constructor
    · rintro ⟨pM,pk,nr,sr,a,b⟩
      have kw : 0<(k:ℝ)-w := by
        have one : (1:ℝ)≤k := by exact_mod_cast pk
        linarith
      have e : R*((k:ℝ)-w)=(k:ℝ)*t-w := by linarith only [b]
      have z : D=(s-R)*((k:ℝ)-w) := by dsimp [D]; linear_combination e
      have dpos : 0<D := z.trans_gt (mul_pos (sub_pos.mpr sr) kw)
      refine ⟨(div_le_iff₀ pt).mpr (by nlinarith only [e,mul_nonneg nr kw.le]),
        (lt_div_iff₀ (sub_pos.mpr st)).mpr (by dsimp [D] at dpos; linarith),?_,
        (eq_div_iff kw.ne').mpr e⟩
      apply (eq_div_iff dpos.ne').mpr; rw [z]; linear_combination ((k:ℝ)-w)*a-(1-w)*e
    · rintro ⟨low,high,mval,rval⟩
      have pk : 0<(k:ℝ) := (div_pos pw pt).trans_le low
      have kn : 0<k := by exact_mod_cast pk
      have one : (1:ℝ)≤k := by exact_mod_cast kn
      have kw : 0<(k:ℝ)-w := by linarith
      have dpos : 0<D := by dsimp [D]; linarith only [(lt_div_iff₀ (sub_pos.mpr st)).mp high]
      have pM : 0<(M:ℝ) :=
        mval.trans_gt (div_pos (mul_pos (mul_pos (sub_pos.mpr lw) pk) (sub_pos.mpr tt)) dpos)
      have e := (eq_div_iff kw.ne').mp rval
      have z : D=(s-R)*((k:ℝ)-w) := by dsimp [D]; linear_combination e
      have nr : 0≤R := by
        rw [rval]; apply div_nonneg _ kw.le
        linarith only [(div_le_iff₀ pt).mp low]
      have sr := pos_of_mul_pos_left (z.symm.trans_gt dpos) kw.le
      refine ⟨by exact_mod_cast pM,kn,nr,by linarith only [sr],?_,by linarith only [e]⟩
      have h := (eq_div_iff dpos.ne').mp mval; rw [z] at h; apply mul_right_cancel₀ kw.ne'
      linear_combination h+(1-w)*e
  refine ⟨equiv _ _,⟨?_,?_⟩⟩
  · rintro ⟨M,R,ok⟩; obtain ⟨l,h,mval,_⟩ := (equiv _ _).mp ok
    exact ⟨l,h,M,ok.1,mval⟩
  · rintro ⟨l,h,M,_,mval⟩; exact ⟨M,copy,(equiv _ _).mpr ⟨l,h,mval,rfl⟩⟩

end MathlibExt.Combinatorics.StickyAddressMultiplicityWindow
