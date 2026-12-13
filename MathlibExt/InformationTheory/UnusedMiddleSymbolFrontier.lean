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

/-- **An unreliable adjacent label makes it optimal to send no middle quantizer symbol.**
Partition a uniform source on $[-1,1]$ into two outer intervals of equal length $a$ and the
remaining center. The channel, with probability $p\in(0,1)$, swaps the middle label with one
outer label. Which outer label can be swapped is unknown to the designer. Use the worse mean
squared error and allow arbitrary real reconstruction values. The zero-width-center design
$a=1$, with reports $-1/2,0,1/2$, minimizes this error exactly when $p\ge2/3$. Below the
threshold a genuine middle cell strictly improves upon that design. Losses below subtract
the common source second moment $1/3$.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, (24.5), p. 480, minimizes squared loss with finitely many reconstruction levels.
Proved here: the empty-cell threshold for a ternary label with uncertain swap direction.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem unused_middle_symbol_frontier (p : ℝ) (pi : p ∈ Ioo (0 : ℝ) 1) :
    let C := fun a l m r : ℝ => a/2*(l^2+r^2)+(1-a)*m^2-a*(2-a)/2*(r-l)
    let R := fun a l m r => (1-p)*C a l m r+p*max (C a m l r) (C a l r m)
    let E := R 1 (-(1/2)) 0 (1/2)
    (∀ a∈Icc (0:ℝ) 1,∀ l m r,E≤R a l m r) ↔ 2/3≤p := by
  intro C R E; let h := 1-p/2; let k := 1-3*p/2
  let D := fun a : ℝ => h-k*(1-a); let H := fun a : ℝ => h*a*(2-a)/2
  have hp : 0<h := by dsimp only [h]; linarith only [pi.2]
  have dn a (ai : a∈Icc (0:ℝ) 1) : 0<D a := by
    have form : D a=(1-a)*p+a*h := by dsimp only [D,h,k]; ring
    rw [form]; by_cases e : a=0
    · rw [e]; simpa using pi.1
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ai.2) pi.1.le)
        (mul_pos (lt_of_le_of_ne ai.1 (Ne.symm e)) hp)
  have du a (ai : a∈Icc (0:ℝ) 1) : D a≤1 := by
    dsimp only [D,k,h]; nlinarith only [mul_nonneg (sub_nonneg.mpr ai.2) (sub_nonneg.mpr pi.2.le),
      mul_nonneg ai.1 pi.1.le]
  have balanced a z : R a (-z) 0 z=D a*z^2-2*H a*z := by
    dsimp only [R,C,D,H,h,k]; rw [show a/2*(0^2+z^2)+(1-a)*(-z)^2-a*(2-a)/2*(z-0)=
        a/2*((-z)^2+0^2)+(1-a)*z^2-a*(2-a)/2*(0-(-z)) by ring,max_self]; ring
  have base : E= -h/4 := by change R 1 _ _ _=_; rw [balanced]; dsimp only [D,H]; ring
  have cap a (ai : a∈Icc (0:ℝ) 1) l m r :
      D a*((r-l)/2)^2-2*H a*((r-l)/2)≤R a l m r := by
    have m₁ := le_max_left (C a m l r) (C a l r m); have m₂ := le_max_right (C a m l r) (C a l r m)
    have gap : (1-p)*C a l m r+p*(C a m l r+C a l r m)/2=
        D a*((r-l)/2)^2-2*H a*((r-l)/2)+D a*((r+l)/2)^2+(1-D a)*m^2 := by
      dsimp only [D,k,h,H,C]; ring
    dsimp only [R]; nlinarith only [gap,mul_le_mul_of_nonneg_left m₁ pi.1.le,
      mul_le_mul_of_nonneg_left m₂ pi.1.le,mul_nonneg (dn a ai).le (sq_nonneg ((r+l)/2)),
      mul_nonneg (sub_nonneg.mpr (du a ai)) (sq_nonneg m)]
  constructor
  · intro all; by_contra! low; have kp : 0<k := by dsimp only [k]; linarith only [low]
    let t := k/(4*h); have tp : 0<t := div_pos kp (by positivity)
    have tu : t<1 := (div_lt_one (by positivity)).mpr (by dsimp only [k,h]; linarith only [pi.2])
    let a := 1-t
    have ai : a∈Icc (0:ℝ) 1 := ⟨sub_nonneg.mpr tu.le,by dsimp only [a]; linarith only [tp]⟩
    let z := H a/D a
    have check := all a ai (-z) 0 z; rw [balanced,base] at check
    have necessary : 4*(H a)^2≤h*D a := by
      have d := dn a ai
      dsimp only [z] at check; field_simp [d.ne'] at check; linarith only [check]
    have te : t*(4*h)=k := div_mul_cancel₀ _ (by positivity)
    dsimp only [H,D,a] at necessary
    nlinarith only [necessary,congrArg (fun e : ℝ => h*t*e) te,
      mul_pos (sq_pos_of_pos hp) (sq_pos_of_pos tp),
      mul_nonneg (sq_nonneg h) (sq_nonneg (t^2))]
  · intro high a ai l m r; rw [base]; apply le_trans _ (cap a ai l m r)
    have kp : k≤0 := by dsimp only [k]; linarith only [high]
    have dh : h≤D a := by
      dsimp only [D]; linarith only [mul_nonpos_of_nonpos_of_nonneg kp (sub_nonneg.mpr ai.2)]
    have ha : H a≤h/2 := by dsimp only [H]; nlinarith only [mul_nonneg hp.le (sq_nonneg (1-a))]
    have hn : 0≤H a := by
      dsimp only [H]; exact div_nonneg (mul_nonneg (mul_nonneg hp.le ai.1)
        (by linarith only [ai.2])) (by norm_num)
    let z := (r-l)/2
    change -h/4≤D a*z^2-2*H a*z
    rcases le_total 0 z with zp|zn
    · nlinarith only [mul_nonneg (sub_nonneg.mpr dh) (sq_nonneg z),
        mul_nonneg (sub_nonneg.mpr ha) zp,mul_nonneg hp.le (sq_nonneg (z-1/2))]
    · nlinarith only [hp,mul_nonneg (dn a ai).le (sq_nonneg z),mul_nonpos_of_nonneg_of_nonpos hn zn]

end InformationTheory
