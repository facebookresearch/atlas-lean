/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

namespace InformationTheory
open Set

/-- **Product coding an unknown swap forces the same marginal code at both positions.**
Two independent bits have distinct known success chances $q<p$ in an unreported order. A
product coding law with positive chances $s,t$ must dominate both assignments pointwise up
to a common multiplicative likelihood-regret factor. Even allowing different coding laws at
the two positions, the unique optimum uses $s=t=z$, where $z$ is one half clipped to $[q,p]$.
Its regret factor is $p(1-q)/(z(1-z))$. Thus biases on one side of one half select the less
extreme source, not their arithmetic mean; on opposite sides the best product code is fair.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise II.19, p. 270, poses a problem about batch prediction regret.
Proved here: the unique product code and its sharp regret factor under an unknown swap.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem swapped_source_product_regret (q p : ℝ) (qp : 0 < q) (lt : q < p) (pu : p < 1) :
    let z := max q (min p (1/2)); let m := p*(1-q)/(z*(1-z)); let I := Ioo (0:ℝ) 1
    let ok := fun s t k : ℝ => p*q≤k*s*t ∧ (1-p)*(1-q)≤k*(1-s)*(1-t) ∧
      p*(1-q)≤k*s*(1-t) ∧ p*(1-q)≤k*t*(1-s)
    IsLeast {k | ∃ s∈I,∃ t∈I,ok s t k} m ∧ ∀ s∈I,∀ t∈I,ok s t m ↔ s=z ∧ t=z := by
  intro z m I ok; have pp := qp.trans lt; have qu := lt.trans pu
  have qz : q≤z := le_max_left ..; have zp : z≤p := max_le lt.le (min_le_left ..)
  have pos := qp.trans_le qz; have zu := zp.trans_lt pu
  have den := mul_pos pos (sub_pos.mpr zu)
  have mp : 0<m := div_pos (mul_pos pp (sub_pos.mpr qu)) den
  have val : m*(z*(1-z))=p*(1-q) := div_mul_cancel₀ _ den.ne'
  have wins : ok z z m := by
    refine ⟨?_,?_,by linarith only [val],by linarith only [val]⟩
    · apply (mul_le_mul_iff_left₀ (sub_pos.mpr zu)).mp
      nlinarith only [congrArg (fun v : ℝ => z*v) val,mul_nonneg pp.le (sub_nonneg.mpr qz)]
    · apply (mul_le_mul_iff_left₀ pos).mp
      nlinarith only [congrArg (fun v : ℝ => (1-z)*v) val,
        mul_nonneg (sub_nonneg.mpr qu.le) (sub_nonneg.mpr zp)]
  have fixed u (ui : u∈I) (safe : ok u u m) : u=z := by
    rcases lt_trichotomy u z with low|h|high
    · exfalso; by_cases large : 1/2<z
      · have eq : z=q := by
          apply max_eq_left; by_contra! no; have e : z=min p (1/2) := max_eq_right no.le
          linarith only [large,e,min_le_right p (1/2)]
        have xx : m*z*z=p*q := by
          apply mul_right_cancel₀ (sub_pos.mpr zu).ne'; rw [←eq] at val ⊢; linear_combination z*val
        nlinarith only [safe.1,xx,mul_pos mp (sub_pos.mpr ((sq_lt_sq₀ ui.1.le pos.le).mpr low))]
      · have gap := mul_pos (sub_pos.mpr low) (show 0<1-u-z by linarith only [large,low])
        nlinarith only [safe.2.2.1,val,mul_pos mp gap]
    · exact h
    · exfalso; by_cases small : z<1/2
      · have eq : z=p := by
          apply le_antisymm zp; by_contra! no
          have j : z<min p (1/2) := lt_min no small; exact j.not_ge (le_max_right ..)
        have xx : m*(1-z)*(1-z)=(1-p)*(1-q) := by
          apply mul_right_cancel₀ pos.ne'; rw [←eq] at val ⊢; linear_combination (1-z)*val
        have gap := mul_pos (sub_pos.mpr high) (show 0<2-z-u by linarith only [ui.2,zu])
        nlinarith only [safe.2.1,xx,mul_pos mp gap]
      · have gap := mul_pos (sub_pos.mpr high) (show 0<u+z-1 by linarith only [small,high])
        nlinarith only [safe.2.2.1,val,mul_pos mp gap]
  have ordered s (si : s∈I) t (ti : t∈I) (st : s≤t) (safe : ok s t m) : s=z ∧ t=z := by
    let u := (s+t)/2; have ui : u∈I := ⟨by dsimp only [u]; linarith only [si.1,ti.1],
      by dsimp only [u]; linarith only [si.2,ti.2]⟩
    have one : s*t≤u*u := by dsimp only [u]; nlinarith only [sq_nonneg (t-s)]
    have two : (1-s)*(1-t)≤(1-u)*(1-u) := by dsimp only [u]; nlinarith only [sq_nonneg (t-s)]
    have gap : 0<2-(t-s) := by linarith only [si.1,ti.2]
    have three : s*(1-t)≤u*(1-u) := by
      dsimp only [u]; nlinarith only [mul_nonneg (sub_nonneg.mpr st) gap.le]
    have yes : ok u u m := by
      obtain ⟨a,b,c,_⟩ := safe; refine ⟨?_,?_,?_,?_⟩ <;>
        nlinarith only [a,b,c,mul_le_mul_of_nonneg_left one mp.le,
          mul_le_mul_of_nonneg_left two mp.le,mul_le_mul_of_nonneg_left three mp.le]
    have eq := fixed u ui yes; have same : s=t := by
      by_contra! ne; have strict := mul_pos (sub_pos.mpr (lt_of_le_of_ne st ne)) gap
      rw [←eq] at val; dsimp only [u] at val; nlinarith only [val,safe.2.2.1,mul_pos mp strict]
    dsimp only [u] at eq; rw [same] at eq ⊢; constructor <;> linarith only [eq]
  have pin s (si : s∈I) t (ti : t∈I) (safe : ok s t m) : s=z ∧ t=z := by
    rcases le_total s t with h|h
    · exact ordered s si t ti h safe
    · have rev : ok t s m := by
        simpa only [ok,mul_right_comm,and_comm,and_left_comm,and_assoc] using safe
      exact (ordered t ti s si h rev).symm
  constructor
  · refine ⟨⟨z,⟨pos,zu⟩,z,⟨pos,zu⟩,wins⟩,?_⟩; rintro k ⟨s,si,t,ti,safe⟩; by_contra! low
    have up h j (hp : 0≤h) (jp : 0≤j) : k*h*j≤m*h*j :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right low.le hp) jp
    have atM : ok s t m := ⟨safe.1.trans (up s t si.1.le ti.1.le),
      safe.2.1.trans (up _ _ (sub_nonneg.mpr si.2.le) (sub_nonneg.mpr ti.2.le)),
      safe.2.2.1.trans (up _ _ si.1.le (sub_nonneg.mpr ti.2.le)),
      safe.2.2.2.trans (up _ _ ti.1.le (sub_nonneg.mpr si.2.le))⟩
    obtain ⟨rfl,rfl⟩ := pin _ si _ ti atM
    nlinarith only [safe.2.2.1,val,mul_pos (sub_pos.mpr low) den]
  · intro s si t ti; exact ⟨pin _ si _ ti,by rintro ⟨rfl,rfl⟩; exact wins⟩

end InformationTheory
