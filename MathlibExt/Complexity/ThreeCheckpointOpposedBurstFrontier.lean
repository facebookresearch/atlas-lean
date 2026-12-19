/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Set

/-- **Three circular checkpoints have a sharp tradeoff between short- and long-burst protection.**
Place three distinct checkpoints on a circle of circumference $n$. A burst starts uniformly;
the system fails when at least two checkpoints are covered. Compare the improvement over a
single checkpoint for a short length $l$ to the penalty relative to one checkpoint at long
length $n-h$, with $0<l<h<2l$ and $3h\le n$. In units of circumference times probability,
write these two quantities as $X,Y$. For every $0\le X\le l$ the least possible $Y$ is
$\max(0,X-(h-l))$, and no other $X$ is possible. For $X\ge h-l$ a layout attains the lower
bound exactly when its two smallest gaps sum to $l+X$. Positive real gaps are allowed;
the same rotation counts apply on a finite circle at integer lengths. The regression
counts actual short and complementary long bursts rather than evaluating gap formulas.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, supplies finite-coordinate sampling for a random
rotation on a finite circle. The two-length protection frontier and its equality condition are
derived here. -/
theorem three_checkpoint_opposed_burst_frontier (n l h : ℝ) (pl : 0 < l) (lh : l < h)
    (short : h < 2 * l) (room : 3 * h ≤ n) :
    let ok := fun a b : ℝ => 0<a ∧ a≤b ∧ b≤n-a-b
    let pair := fun k v : ℝ => max 0 (k-v)+max 0 (k-(n-v))
    let tri := fun k (a b c : ℝ) => max 0 (k-(n-a))+max 0 (k-(n-b))+max 0 (k-(n-c))
    let gain := fun k a b => let c := n-a-b
      k-(pair k a+pair k b+pair k c-2*tri k a b c)
    (∀ a b,ok a b → gain l a b∈Icc 0 l ∧ max 0 (gain l a b-(h-l))≤gain h a b ∧
      (h-l≤gain l a b → (gain h a b=gain l a b-(h-l) ↔ a+b=l+gain l a b))) ∧
      ∀ x∈Icc (0:ℝ) l,∃ a b,ok a b ∧ gain l a b=x ∧ gain h a b=max 0 (x-(h-l)) := by
  intro ok pair tri gain; have ph := pl.trans lh
  let cap := fun k a b : ℝ => min k (min a (max 0 (a+b-k)))
  have form k a b (pk : 0<k) (kh : k≤h) (good : ok a b) : gain k a b=cap k a b := by
    obtain ⟨pa,ab,bc⟩ := good
    have kc : k≤n-a-b := by linarith only [ab,bc,kh,room]
    have ka : k≤n-a := by linarith only [kc,ab,pa]
    have kb : k≤n-b := by linarith only [kc,pa]
    dsimp only [gain,pair,tri]; rw [max_eq_left (sub_nonpos.mpr ka),max_eq_left (sub_nonpos.mpr kb),
      max_eq_left (sub_nonpos.mpr kc),show n-(n-a-b)=a+b by ring]
    dsimp only [cap]; simp only [max_def,min_def]; split_ifs <;> linarith
  have floor k a b (pk : 0≤k) (pa : 0≤a) : 0≤cap k a b :=
    le_min pk (le_min pa (le_max_left _ _))
  have result a b (good : ok a b) :
      cap l a b∈Icc 0 l ∧ max 0 (cap l a b-(h-l))≤cap h a b ∧
      (h-l≤cap l a b → (cap h a b=cap l a b-(h-l) ↔ a+b=l+cap l a b)) := by
    let x := cap l a b; let y := cap h a b
    have px : 0≤x := floor _ _ _ pl.le good.1.le; have xl : x≤l := min_le_left _ _
    have xa : x≤a := (min_le_right _ _).trans (min_le_left _ _)
    have xc : x≤max 0 (a+b-l) := (min_le_right _ _).trans (min_le_right _ _)
    have py : 0≤y := floor _ _ _ ph.le good.1.le
    have live (ex : 0<x) : l+x≤a+b := by
      rcases le_max_iff.mp xc with zero|more; · linarith only [zero,ex]
      linarith only [more]
    have bound : x-(h-l)≤y := by
      rcases le_or_gt x 0 with z|ex; · linarith only [z,py,lh]
      apply le_min (by linarith only [xl,lh]); apply le_min (by linarith only [xa,lh])
      exact (show x-(h-l)≤a+b-h by linarith only [live ex]).trans (le_max_right _ _)
    refine ⟨⟨px,xl⟩,max_le py bound,?_⟩; intro dx
    have ex : 0<x := lt_of_lt_of_le (sub_pos.mpr lh) dx
    have ey : 0≤x-(h-l) := sub_nonneg.mpr dx
    change y=x-(h-l) ↔ a+b=l+x
    constructor
    · intro e; by_contra! ne; have big := lt_of_le_of_ne (live ex) ne.symm
      have tall : x-(h-l)<y := lt_min (by linarith only [xl,lh])
        (lt_min (by linarith only [xa,lh]) ((by linarith only [big] : x-(h-l)<a+b-h).trans_le
          (le_max_right _ _)))
      linarith only [e,tall]
    · intro eq; apply le_antisymm _ bound
      have e : a+b-h=x-(h-l) := by linarith only [eq]
      exact ((min_le_right _ _).trans (min_le_right _ _)).trans (by rw [e,max_eq_right ey])
  constructor
  · intro a b good; rw [form _ _ _ pl lh.le good,form _ _ _ ph le_rfl good]; exact result a b good
  · intro x hx; rcases eq_or_lt_of_le hx.1 with eq|pos
    · subst x; let a := l/3; have good : ok a a := by
        dsimp only [ok,a]; exact ⟨by positivity,le_rfl,by linarith only [room,lh,pl]⟩
      refine ⟨a,a,good,?_,?_⟩
      · rw [form _ _ _ pl lh.le good]; dsimp only [cap,a]
        rw [max_eq_left (by linarith : l/3+l/3-l≤0),
          min_eq_right (show (0:ℝ)≤l/3 by positivity),min_eq_right pl.le]
      · rw [form _ _ _ ph le_rfl good]; dsimp only [cap,a]
        rw [max_eq_left (by linarith : l/3+l/3-h≤0),
          min_eq_right (show (0:ℝ)≤l/3 by positivity),min_eq_right ph.le,
          max_eq_left (by linarith only [lh])]
    · have good : ok x l := ⟨pos,hx.2,by linarith only [hx.2,lh,room]⟩
      refine ⟨x,l,good,?_,?_⟩
      · rw [form _ _ _ pl lh.le good]; dsimp only [cap]; simp [max_eq_right hx.1,min_eq_right hx.2]
      · rw [form _ _ _ ph le_rfl good]; dsimp only [cap]; rw [show x+l-h=x-(h-l) by ring]
        have B := max_le hx.1 (show x-(h-l)≤x by linarith only [lh])
        rw [min_eq_right B,min_eq_right (B.trans (hx.2.trans lh.le))]

end MathlibExt.Probability
