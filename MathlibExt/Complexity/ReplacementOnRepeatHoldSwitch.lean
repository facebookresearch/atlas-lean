/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Set Filter

/-- **The best long hold in a replacement-on-repeat urn moves from the first run to the third.**
A draw beginning a new color run is discarded; repeated draws in that run are returned.
Observe four alternating color runs but not their initial color. Give the even runs no
extra draws and split $n\ge1$ extra draws between the two odd runs. With initial counts
$R,B$ satisfying $2<B$ and $B+1<R$, no interior split maximizes the probability of the
resulting run-length word. At one extra draw the first run is strictly best. Eventually
the third is strictly best, and once its score equals or exceeds the first run's score,
it is strictly better at every larger depth. Thus there is at most one tied depth.
The scores below drop a common positive factor for the four run-start draws. The algebra
allows real counts in the stated range. The regression counts actual urn tickets.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, describes finite-coordinate samples. The
concentration and single-switch conclusions for a replacement-on-repeat urn are derived here. -/
theorem replacement_on_repeat_hold_switch (R B : ℝ) (pb : 2 < B) (sep : B + 1 < R) :
    let x := (R-1)/(R+B-1); let y := (B-1)/(R+B-1)
    let X := (R-2)/(R+B-3); let Y := (B-2)/(R+B-3)
    let score := fun (n i : ℕ) => x^i*X^(n-i)+y^i*Y^(n-i)
    (∀ n>0,∀ i≤n,(∀ j≤n,score n j≤score n i) ↔
      (i=0 ∧ score n n≤score n 0) ∨ (i=n ∧ score n 0≤score n n)) ∧
      score 1 0<score 1 1 ∧ (∀ i j : ℕ,0 < i → i < j → score i i≤score i 0 → score j j<score j 0) ∧
      ∀ᶠ j : ℕ in atTop,score j j<score j 0 := by
  intro x y X Y score
  have den : 0<R+B-1 := by linarith
  have Den : 0<R+B-3 := by linarith
  have py : 0<y := div_pos (by linarith) den; have pY : 0<Y := div_pos (by linarith) Den
  have xy : y<x := div_lt_div_of_pos_right (by linarith) den
  have xX : x<X := (div_lt_div_iff₀ den Den).mpr (by nlinarith only [sep])
  have Yy : Y<y := (div_lt_div_iff₀ Den den).mpr (by nlinarith only [sep])
  have px := py.trans xy; have pX := px.trans xX
  have head n : score n n=x^n+y^n := by simp [score]
  have tail n : score n 0=X^n+Y^n := by simp [score]
  have vertex n i (hi : i≤n) (win : ∀ j≤n,score n j≤score n i) : i=0 ∨ i=n := by
    by_contra! bad; let j := i-1; let l := n-i-1
    have mid : i=j+1 := by dsimp only [j]; omega
    have N : n=j+1+1+l := by dsimp only [j,l]; omega
    have left := win j (by omega); have right := win (j+1+1) (by omega)
    have val (u v : ℝ) :
        u^j*v^(n-j)+u^(j+1+1)*v^(n-(j+1+1))-2*u^i*v^(n-i)=u^j*v^l*(u-v)^2 := by
      rw [show n-j=l+2 by omega,show n-(j+1+1)=l by omega,show n-i=l+1 by omega,mid]
      simp only [pow_succ]; ring
    dsimp only [score] at left right; linarith only [left,right,val x X,val y Y,
      mul_pos (mul_pos (pow_pos px j) (pow_pos pX l)) (sq_pos_of_ne_zero (sub_ne_zero.mpr xX.ne)),
      mul_nonneg (mul_nonneg (pow_nonneg py.le j) (pow_nonneg pY.le l)) (sq_nonneg (y-Y))]
  have peak n : ∀ i≤n,score n i≤max (score n 0) (score n n) := by
    obtain ⟨j,hj,win⟩ := (Finset.range (n+1)).exists_max_image (score n) (by simp)
    have W i (h : i≤n) := win i (Finset.mem_range.mpr (by omega : i<n+1))
    rcases vertex n j (by have := Finset.mem_range.mp hj; omega) W with rfl|rfl
    · exact fun i hi => (W i hi).trans (le_max_left _ _)
    · exact fun i hi => (W i hi).trans (le_max_right _ _)
  have sum {u v : ℝ} (pu : 0<u) (uv : u<v) (n : ℕ) :
      (n:ℝ)*u^n*(v-u)≤u*(v^n-u^n) ∧ v*(v^n-u^n)≤n*v^n*(v-u) := by
    induction n with
    | zero => simp
    | succ n ih =>
      have nn := pow_le_pow_left₀ pu.le uv.le n; have pv := pu.trans uv
      have a := mul_nonneg (sub_pos.mpr uv).le (sub_nonneg.mpr nn)
      have L := mul_le_mul_of_nonneg_left ih.1 pu.le; have U := mul_le_mul_of_nonneg_left ih.2 pv.le
      simp only [pow_succ,Nat.cast_succ]; constructor <;> nlinarith only [L,U,
        mul_nonneg pu.le a,mul_nonneg pv.le a]
  have grow n (hn : 0<n) (e : x^n+y^n≤X^n+Y^n) : x^(n+1)+y^(n+1)<X^(n+1)+Y^(n+1) := by
    have L := (sum px xX n).2; have U := (sum pY Yy n).1
    have pp := sub_pos.mpr (pow_lt_pow_left₀ Yy pY.le hn.ne')
    have pn : 0<(n:ℝ) := by exact_mod_cast hn
    have pos := mul_pos (mul_pos (add_pos pn zero_lt_one) (sub_pos.mpr xy)) pp
    have e' := mul_nonneg (mul_nonneg (add_pos pn zero_lt_one).le px.le)
      (show 0≤(X^n-x^n)-(y^n-Y^n) by linarith only [e])
    have ll := mul_nonneg (sub_pos.mpr xX).le (sub_nonneg.mpr (pow_le_pow_left₀ px.le xX.le n))
    have uu := mul_nonneg (sub_pos.mpr Yy).le (sub_nonneg.mpr (pow_le_pow_left₀ pY.le Yy.le n))
    apply (mul_lt_mul_iff_right₀ pn).mp; simp only [pow_succ]
    nlinarith only [L,U,pos,e',ll,uu]
  refine ⟨?_,?_,?_,?_⟩
  · intro n _ i hi; constructor
    · intro win; rcases vertex n i hi win with rfl|rfl
      · exact Or.inl ⟨rfl,win n le_rfl⟩
      · exact Or.inr ⟨rfl,win 0 (Nat.zero_le _)⟩
    · rintro (⟨e,h⟩|⟨e,h⟩) j hj <;> rw [e]
      · exact (peak n j hj).trans (max_le le_rfl h)
      · exact (peak n j hj).trans (max_le h le_rfl)
  · rw [head,tail]; simp only [pow_one]; dsimp only [X,Y,x,y]; rw [←add_div,←add_div]
    apply (div_lt_div_iff₀ Den den).mpr; nlinarith only [pb,sep]
  · intro i j pi ij h; rw [head,tail] at h ⊢
    induction j,ij using Nat.le_induction with
    | base => exact grow i pi h
    | succ j hj ih => exact grow j (by omega) ih.le
  · have tend := tendsto_pow_atTop_atTop_of_one_lt ((one_lt_div px).mpr xX)
    filter_upwards [tend.eventually_gt_atTop 2] with n e
    rw [head,tail]; rw [div_pow] at e; have high := (lt_div_iff₀ (pow_pos px n)).mp e
    linarith only [high,pow_le_pow_left₀ py.le xy.le n,pow_pos pY n]

end MathlibExt.Probability
