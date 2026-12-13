/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

namespace InformationTheory
open Finset

/-- **Unanimous mixed-size batches can reverse the likelihood order of two labels.**
Two labelled sources assign positive masses $a,b$ and $c,d$ to a pair of named labels. Retain a
batch only when all its independent draws agree, and hide its size. With nonnegative size weights
$w$ the unnormalized label response is $F(x)=\sum_n w_n x^{n+1}$. Separate normalization of
the two source histograms does not affect their two-label likelihood ranking. Assume $ad>bc$.
Every fixed size preserves this strict cross-product order. Every finite size mixture keeps
the order weakly exactly when $\max(a,d)\ge\max(b,c)$. Otherwise a two-size mixture, with
one size equal to one, suffices for strict reversal. Weights need not be normalized since a
common rescaling does not affect the inequality.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise II.2, p. 265, considers a finite family of source laws.
Proved here: the exact robust ranking criterion for an unrecorded unanimous-batch mixture.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem mixed_batch_likelihood_order (a b c d : ℝ) (ap : 0 < a) (bp : 0 < b)
    (cp : 0 < c) (dp : 0 < d) (order : b * c < a * d) :
    let F := fun (I : Finset ℕ) (w : ℕ → ℝ) x => ∑ i∈I,w i*x^(i+1)
    ((∀ I w,(∀ i∈I,0≤w i) → F I w b*F I w c≤F I w a*F I w d) ↔ max b c≤max a d) ∧
      (max a d<max b c → ∃ n : ℕ,∃ t>0,(a+t*a^(n+1))*(d+t*d^(n+1))<
        (b+t*b^(n+1))*(c+t*c^(n+1))) := by
  classical
  intro F
  have sorted (x y u v : ℝ) (xp : 0<x) (yp : 0<y) (up : 0<u) (vp : 0<v)
      (ux : u≤x) (vx : v≤x) (prod : u*v≤x*y) (n : ℕ) : u^n+v^n≤x^n+y^n := by
    have ux' := pow_le_pow_left₀ up.le ux n; have vx' := pow_le_pow_left₀ vp.le vx n
    have pr := pow_le_pow_left₀ (mul_pos up vp).le prod n; rw [mul_pow,mul_pow] at pr
    apply (mul_le_mul_iff_right₀ (pow_pos xp n)).mp
    nlinarith only [pr,mul_nonneg (sub_nonneg.mpr ux') (sub_nonneg.mpr vx')]
  have forward (h : max b c≤max a d) I w (pw : ∀ i∈I,0≤w i) : F I w b*F I w c≤F I w a*F I w d := by
    have powers n : b^n+c^n≤a^n+d^n := by
      rcases le_total d a with le|le
      · rw [max_eq_left le] at h; exact sorted a d b c ap dp bp cp (le_max_left .. |>.trans h)
          ((le_max_right ..).trans h) order.le n
      · rw [max_eq_right le] at h; have e := sorted d a b c dp ap bp cp ((le_max_left ..).trans h)
            ((le_max_right ..).trans h) (by linarith only [order]) n
        linarith only [e]
    have ordered (i j : ℕ) (le : j ≤ i) : b^i*c^j+b^j*c^i≤a^i*d^j+a^j*d^i := by
      obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le le
      have ej := pow_le_pow_left₀ (mul_pos bp cp).le order.le j
      have e := mul_le_mul ej (powers n) (add_nonneg (pow_pos bp n).le (pow_pos cp n).le)
        (pow_pos (mul_pos ap dp) j).le
      simp only [pow_add,mul_pow] at e ⊢; linarith only [e]
    have sm (i j : ℕ) : b^i*c^j+b^j*c^i≤a^i*d^j+a^j*d^i := by
      rcases le_total j i with h|h
      · exact ordered i j h
      · linarith only [ordered j i h]
    have expand x y : F I w x*F I w y+F I w y*F I w x=
        ∑ i∈I,∑ j∈I,w i*w j*(x^(i+1)*y^(j+1)+x^(j+1)*y^(i+1)) := by
      dsimp only [F]; rw [sum_mul,sum_mul,←sum_add_distrib]; apply sum_congr rfl; intro i _
      rw [mul_sum,mul_sum,←sum_add_distrib]; apply sum_congr rfl; intro j _; ring
    have e := sum_le_sum (s:=I) (fun i hi => sum_le_sum (s:=I) fun j hj =>
      mul_le_mul_of_nonneg_left (sm (i+1) (j+1)) (mul_nonneg (pw i hi) (pw j hj)))
    rw [←expand,←expand] at e; linarith only [e]
  have reverse (gap : max a d<max b c) : ∃ n : ℕ,∃ t>0,(a+t*a^(n+1))*(d+t*d^(n+1))<
      (b+t*b^(n+1))*(c+t*c^(n+1)) := by
    let x := max a d; let y := max b c; have xp := ap.trans_le (le_max_left a d)
    have yp := bp.trans_le (le_max_left b c); change x<y at gap
    have gt : 1<y/x := (one_lt_div xp).mpr gap
    obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (4*a*d/(b*c)) gt
    let t := 1/x^n; have tp : 0<t := one_div_pos.mpr (pow_pos xp n)
    have val u : u+t*u^(n+1)=u*(1+(u/x)^n) := by dsimp only [t]; rw [div_pow,pow_succ]; ring
    have upper u (up : 0<u) (ux : u≤x) : u+t*u^(n+1)≤2*u := by
      rw [val]; have e : (u/x)^n≤1 := pow_le_one₀ (div_nonneg up.le xp.le) ((div_le_one xp).mpr ux)
      nlinarith only [mul_le_mul_of_nonneg_left e up.le]
    have hu := mul_le_mul (upper a ap (le_max_left ..)) (upper d dp (le_max_right ..))
      (by positivity) (by positivity)
    refine ⟨n,t,tp,?_⟩; have hl := (div_lt_iff₀ (mul_pos bp cp)).mp hn
    rw [val b,val c]; dsimp only [y] at hl; rcases le_total c b with l|l
    · rw [max_eq_left l] at hl
      nlinarith only [hl,hu,mul_nonneg (mul_pos bp cp).le (pow_nonneg (div_nonneg cp.le xp.le) n),
        mul_nonneg (mul_pos bp cp).le (mul_nonneg (pow_nonneg (div_nonneg bp.le xp.le) n)
          (pow_nonneg (div_nonneg cp.le xp.le) n)),mul_pos bp cp]
    · rw [max_eq_right l] at hl
      nlinarith only [hl,hu,mul_nonneg (mul_pos bp cp).le (pow_nonneg (div_nonneg bp.le xp.le) n),
        mul_nonneg (mul_pos bp cp).le (mul_nonneg (pow_nonneg (div_nonneg bp.le xp.le) n)
          (pow_nonneg (div_nonneg cp.le xp.le) n)),mul_pos bp cp]
  refine ⟨⟨?_,forward⟩,reverse⟩; intro all; by_contra! gap
  obtain ⟨n,t,tp,bad⟩ := reverse gap
  have nz : n≠0 := by
    rintro rfl; simp only [Nat.zero_add,pow_one] at bad
    nlinarith only [bad,mul_pos (sub_pos.mpr order) (sq_pos_of_pos (show 0<1+t by positivity))]
  let w := fun i : ℕ => if i=0 then (1:ℝ) else t
  have e := all ({0,n}:Finset ℕ) w (fun i _ => by dsimp only [w]; split_ifs <;> positivity)
  simp [F,w,nz,Ne.symm nz] at e; linarith only [e,bad]

end InformationTheory
