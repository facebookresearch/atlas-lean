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

/-- **Partial collision rejection before full rejection gives a smaller worst ternary spread.**
At each stage draw two iid labels from the current ternary law, suppress an equal pair with
probability $k$, and keep the first label otherwise. The new law is the conditional law of
that label. In units of the lightest mass write the input weights as $(1,m,r)$ with $r>1$
and $1\le m\le r$. Use one partial screen $0<k<1$ and one full screen. Over unknown $m$,
the greatest final heaviest-to-lightest ratio for partial then full is $(1+R)/2$, where
$R=r(1+r+(1-k)r)/(1+2r-k)$. Even this worst case is strictly below the reverse order's
ratio for the particular input $(1,r,r)$. Thus the order matters without any uncertainty
about the two screening strengths.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise I.50, p. 186, compares sampling with and without replacement.
Proved here: the strict screen-order comparison for two successive conditional marginals.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem collision_screen_order_gap (k r : ℝ) (ki : k ∈ Ioo (0 : ℝ) 1) (rr : 1 < r) :
    let F := fun c m x : ℝ => x*(1+m+(1-c)*x)/(1-c+m+x)
    let step := fun c (z : ℝ × ℝ) => (F c z.2 z.1,F c z.1 z.2)
    let out := fun c d m => (step d (step c (m,r))).2
    let M := (1+F k r r)/2
    IsGreatest (out k 1 '' Icc (1:ℝ) r) M ∧ M<out 1 k r := by
  intro F step out M
  have mono (c m x : ℝ) (cn : 0<c) (cu : c≤1) (ml : 1≤m) (mx : m≤x) :
      1≤F c x m ∧ F c x m≤F c m x ∧ F c m x≤F c x x := by
    have mp := zero_lt_one.trans_le ml; have xp := mp.trans_le mx
    have den : 0<1-c+m+x := by linarith only [cu,mp,xp]
    have den' : 0<1-c+x+m := by linarith only [den]
    have den₂ : 0<1-c+x+x := by linarith only [den,mx]
    dsimp only [F]; rw [show 1-c+x+m=1-c+m+x by ring]
    refine ⟨(le_div_iff₀ den).mpr ?_,(div_le_div_iff_of_pos_right den).mpr ?_,
      (div_le_div_iff₀ den den₂).mpr ?_⟩
    · nlinarith only [mul_nonneg (sub_nonneg.mpr ml)
        (show 0≤x+(1-c)*(m+1) by have h := sub_nonneg.mpr cu; positivity)]
    · nlinarith only [mul_nonneg (sub_nonneg.mpr mx)
        (show 0≤1+(1-c)*(x+m) by have h := sub_nonneg.mpr cu; positivity)]
    · nlinarith only [mul_nonneg (mul_nonneg (mul_pos xp cn).le (sub_nonneg.mpr (ml.trans mx)))
        (sub_nonneg.mpr mx)]
  have equalize x (xp : 0<x) : F 1 x x=(1+x)/2 := by dsimp only [F]; field_simp; ring
  have rp := zero_lt_one.trans rr
  have kp := ki.1; have ku := ki.2
  have first : out k 1 r=M := by
    dsimp only [out,step,M]
    rw [equalize _ (zero_lt_one.trans_le (mono k r r kp ku.le rr.le le_rfl).1)]
  refine ⟨⟨⟨r,⟨rr.le,le_rfl⟩,first⟩,?_⟩,?_⟩
  · rintro z ⟨m,⟨ml,mr⟩,rfl⟩; obtain ⟨lo,order,top⟩ := mono k m r kp ku.le ml mr
    have xp := zero_lt_one.trans_le (lo.trans order)
    have h := (mono 1 (F k r m) (F k m r) zero_lt_one le_rfl lo order).2.2
    rw [equalize _ xp] at h; dsimp only [out,step,M]; linarith only [h,top]
  · dsimp only [out,step,M]; rw [equalize _ rp]
    let x := (1+r)/2
    have den : 0<1-k+r+r := by linarith only [rr,ku]
    have den' : 0<1-k+x+x := by dsimp only [x]; linarith only [rr,ku]
    have delta : F k x x-(1+F k r r)/2=
        k*(1-k)*(r-1)^2/(4*(1-k+r+r)*(1-k+x+x)) := by
      dsimp only [F,x] at *; field_simp; ring
    have p : 0<k*(1-k)*(r-1)^2/(4*(1-k+r+r)*(1-k+x+x)) :=
      div_pos (mul_pos (mul_pos kp (sub_pos.mpr ku)) (sq_pos_of_pos (sub_pos.mpr rr)))
        (by positivity)
    exact sub_pos.mp (delta ▸ p)

end InformationTheory
