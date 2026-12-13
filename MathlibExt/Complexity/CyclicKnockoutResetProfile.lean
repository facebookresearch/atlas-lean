/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Set

/-- **Cyclic knockout needs a larger uniform reset globally than near the fair composition.**
Draw two names independently from three shares. Like names survive; against a different
name the first beats the second, the second beats the third, and the third beats the first.
After this contest keep its outcome with probability $s$ and otherwise choose uniformly.
Write $r$ for total variation distance from uniform, equivalently the largest absolute
coordinate deviation here. The greatest next distance is $sr(4/3+r)$ for $r\le1/3$ and
$s[r+(1/3+r)(2/3-r)]$ for $1/3\le r\le2/3$. Both pieces are attained. The reset
prevents an increase at every composition exactly when $s\le3/5$, but already does so
throughout some neighborhood of the fair composition exactly when $s<3/4$. Equality at
the local threshold does not suffice for even a small neighborhood.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, supplies independent finite draws. The radial
envelope and the two reset thresholds are local. -/
theorem cyclic_knockout_reset_profile (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
    let rad := fun x y z : ℝ => max |x| (max |y| |z|)
    let ok := fun x y z : ℝ => x+y+z=0 ∧ -(1/3:ℝ)≤x ∧ -(1/3:ℝ)≤y ∧ -(1/3:ℝ)≤z
    let gain := fun x y z : ℝ => x+(1/3+x)*(y-z)
    let next := fun x y z : ℝ => s*rad (gain x y z) (gain y z x) (gain z x y)
    let B := fun r : ℝ => if r≤1/3 then r*(4/3+r) else r+(1/3+r)*(2/3-r)
    (∀ r∈Icc (0:ℝ) (2/3),IsGreatest
      {v | ∃ x y z,ok x y z ∧ rad x y z=r ∧ next x y z=v} (s*B r)) ∧
      ((∀ x y z,ok x y z → next x y z≤rad x y z) ↔ s≤3/5) ∧
      ((∃ e>0,∀ x y z,ok x y z → rad x y z≤e → next x y z≤rad x y z) ↔ s<3/4) := by
  intro rad ok gain next B
  have box x y z (O : ok x y z) : rad x y z∈Icc (0:ℝ) (2/3) := by
    obtain ⟨sum,lx,ly,lz⟩ := O
    exact ⟨(abs_nonneg x).trans (le_max_left _ _),max_le (abs_le.mpr (by constructor <;> linarith))
      (max_le (abs_le.mpr (by constructor <;> linarith))
        (abs_le.mpr (by constructor <;> linarith)))⟩
  have bounds x y z (O : ok x y z) : next x y z≤s*B (rad x y z) := by
    let r := rad x y z
    obtain ⟨sum,lx,ly,lz⟩ := O
    have rr := box x y z ⟨sum,lx,ly,lz⟩
    have single a b c (sum0 : a+b+c=0) (la : -(1/3:ℝ)≤a) (lb : -(1/3:ℝ)≤b)
        (lc : -(1/3:ℝ)≤c) (ua : |a|≤r) (ub : |b|≤r) (uc : |c|≤r) : |gain a b c|≤B r := by
      have ap : 0≤1/3+a := by linarith only [la]
      have ab := abs_le.mp ua; have bb := abs_le.mp ub; have cb := abs_le.mp uc
      by_cases small : r≤1/3
      · have diff : |b-c|≤2*r-|a| := by
          apply abs_le.mpr; rcases le_total 0 a with p|p
          · rw [abs_of_nonneg p]; constructor <;> linarith only [sum0,bb.1,bb.2,cb.1,cb.2]
          · rw [abs_of_nonpos p]; constructor <;> linarith only [sum0,bb.1,bb.2,cb.1,cb.2]
        calc |gain a b c| ≤ |a|+|(1/3+a)*(b-c)| := abs_add_le _ _
             _ ≤ |a|+(1/3+|a|)*(2*r-|a|) := by
               rw [abs_mul,abs_of_nonneg ap]; gcongr; exact le_abs_self _
             _ ≤ B r := by dsimp only [B]; rw [ite_eq_left small]
                           nlinarith only [mul_nonneg (sub_nonneg.mpr ua)
                             (show 0≤2/3+r-|a| by linarith only [ua])]
      · dsimp only [B]; rw [ite_eq_right small]; apply abs_le.mpr
        have rt : r≤2/3 := rr.2
        have bnd : r≤r+(1/3+r)*(2/3-r) := by
          have r0 : 0≤r := rr.1
          linarith only [mul_nonneg (show 0≤1/3+r by linarith only [r0]) (sub_nonneg.mpr rt)]
        have non := mul_nonneg ap (show 0≤1/3+a+2*(1/3+b) by linarith only [la,lb])
        have identity : 1/3+gain a b c=(1/3+a)*(1/3+a+2*(1/3+b)) := by
          dsimp only [gain]; linear_combination -(1/3+a)*sum0
        have na : a≤r := ab.2
        have term := mul_nonneg (sub_nonneg.mpr na) (show 0≤4/3-r-a by linarith only [rt,na])
        have diff : b-c≤2/3-a := by linarith only [sum0,lc]
        dsimp only [gain]; constructor
        · dsimp only [gain] at identity
          linarith only [identity,non,bnd,not_le.mp small]
        · nlinarith only [term,mul_le_mul_of_nonneg_left diff ap]
    have xa : |x|≤r := le_max_left _ _
    have ya : |y|≤r := (le_max_left _ _).trans (le_max_right _ _)
    have za : |z|≤r := (le_max_right _ _).trans (le_max_right _ _)
    exact mul_le_mul_of_nonneg_left (max_le (single x y z sum lx ly lz xa ya za)
      (max_le (single y z x (by linarith only [sum]) ly lz lx ya za xa)
        (single z x y (by linarith only [sum]) lz lx ly za xa ya))) hs.1
  have peak r (pr : r∈Icc (0:ℝ) (2/3)) : IsGreatest
      {v | ∃ x y z,ok x y z ∧ rad x y z=r ∧ next x y z=v} (s*B r) := by
    have make x y z (O : ok x y z) (dist : rad x y z=r) (edge : gain x y z=B r) :
        next x y z=s*B r := by
      have low : gain x y z≤rad (gain x y z) (gain y z x) (gain z x y) :=
        (le_abs_self _).trans (le_max_left _ _)
      exact le_antisymm (dist ▸ bounds x y z O) (edge ▸ mul_le_mul_of_nonneg_left low hs.1)
    constructor
    · by_cases sub : r≤1/3
      · have O : ok r 0 (-r) := by
          exact ⟨by ring,by linarith only [pr.1],by norm_num,by linarith only [sub]⟩
        have dist : rad r 0 (-r)=r := by simp [rad,abs_of_nonneg pr.1,pr.1]
        exact ⟨r,0,-r,O,dist,make _ _ _ O dist (by dsimp only [gain,B]; rw [ite_eq_left sub]; ring)⟩
      · have O : ok r (1/3-r) (-1/3) := by
          exact ⟨by ring,by linarith only [pr.1],by linarith only [pr.2],by norm_num⟩
        have dist : rad r (1/3-r) (-1/3)=r := by
          dsimp only [rad]; rw [abs_of_nonneg pr.1,max_eq_left]
          apply max_le <;> apply abs_le.mpr <;>
            constructor <;> linarith only [pr.1,pr.2,not_le.mp sub]
        exact ⟨r,1/3-r,-1/3,O,dist,
          make _ _ _ O dist (by dsimp only [gain,B]; rw [ite_eq_right sub]; ring)⟩
    · rintro v ⟨x,y,z,O,rfl,rfl⟩; exact bounds x y z O
  have witness r (pr : r∈Icc (0:ℝ) (2/3)) := (peak r pr).1
  refine ⟨peak,⟨?_,?_⟩,⟨?_,?_⟩⟩
  · intro safe; obtain ⟨x,y,z,O,rr,v⟩ := witness (1/3) (by norm_num)
    have h := safe x y z O; rw [v,rr] at h; norm_num [B] at h; linarith
  · intro h x y z O; let r := rad x y z; have hr := box x y z O
    have R : B r≤5/3*r := by
      dsimp only [B]; split
      · rename_i small; nlinarith only [mul_nonneg hr.1 (sub_nonneg.mpr small)]
      · rename_i large; nlinarith only [mul_nonneg (sub_nonneg.mpr (not_le.mp large).le)
          (show 0≤r+2/3 by linarith only [hr.1])]
    apply (bounds x y z O).trans; calc s*B r≤s*(5/3*r) := mul_le_mul_of_nonneg_left R hs.1
                                      _ ≤ r := by nlinarith only [mul_le_mul_of_nonneg_right h hr.1]
  · rintro ⟨e,ep,safe⟩; let r := min e (1/6:ℝ)
    have pos : 0<r := lt_min ep (by norm_num)
    have small : r≤1/3 := (min_le_right _ _).trans (by norm_num)
    obtain ⟨x,y,z,O,rr,v⟩ := witness r ⟨pos.le,by linarith only [small]⟩
    have h := safe x y z O (rr ▸ min_le_left _ _); rw [v,rr] at h
    dsimp only [B] at h; rw [ite_eq_left small] at h; by_contra! no
    nlinarith only [h,mul_le_mul_of_nonneg_right no (mul_nonneg pos.le
      (show 0≤4/3+r by linarith only [pos])),sq_pos_of_pos pos]
  · intro h; let e := min (1/3:ℝ) (1-s*(4/3)); have pos : 0<e := lt_min (by norm_num) (by linarith)
    refine ⟨e,pos,?_⟩; intro x y z O within; let r := rad x y z; have rr := (box x y z O).1
    have small : r≤1/3 := within.trans (min_le_left _ _)
    have room : r≤1-s*(4/3) := within.trans (min_le_right _ _)
    apply (bounds x y z O).trans; change s*B r≤r; dsimp only [B]; rw [ite_eq_left small]
    have mr : s*(4/3+r)≤1 := by nlinarith only [room,mul_le_mul_of_nonneg_right hs.2 rr]
    nlinarith only [mul_le_mul_of_nonneg_left mr rr]

end MathlibExt.Probability
