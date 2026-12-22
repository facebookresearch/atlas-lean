/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

namespace InformationTheory
open Finset

/-- **A three-survivor slope design can switch its short gaps only once.**
Take $2m+1$ ordered, equal-variance readings of a line on a span of length $mh$. Every gap
is at least $d$, where $0<2d<h$, and only three readings may survive. With an unknown
intercept the slope information for gaps $x,y$ is proportional to $E=x^2+xy+y^2$. Its
minimum over survivor triples occurs on consecutive readings: shortening either gap cannot
increase this expression. Write $L_i,R_i$ for the successive pairs of gaps. The sharp floor
in these units is $h^2-d(h-d)$. Every attaining block is $(d,h-d)$ or its reverse, and the
left gaps are nondecreasing, so the former blocks precede the latter. Conversely every such
single-switch layout attains the floor; uniform spacing does not.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise VI.3, p. 660, poses a fixed-design regression problem.
Proved here: the sharp three-survivor precision floor and its ordered gap layouts.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem three_survivor_slope_layout (m : ℕ) (mn : 0 < m) (h d : ℝ) (dp : 0 < d)
    (room : 2 * d < h) (L R : ℕ → ℝ) (minGap : ∀ i < m, d ≤ L i ∧ d ≤ R i)
    (span : (∑ i ∈ range m, (L i + R i)) = m * h) :
    let E := fun x y : ℝ => x^2+x*y+y^2
    let ok := fun q => (∀ i<m,q≤E (L i) (R i)) ∧ ∀ i,i+1<m → q≤E (R i) (L (i+1))
    let H := h^2-d*(h-d)
    (∀ q,H<q → ¬ok q) ∧ (ok H ↔ (∀ i<m,(L i=d ∧ R i=h-d) ∨ (L i=h-d ∧ R i=d)) ∧
      ∀ i,i+1<m → L i≤L (i+1)) := by
  intro E ok H
  have local' x y (xl : d≤x) (yl : d≤y) (win : H≤E x y) : h≤x+y := by
    by_contra! lt; have slack := mul_nonneg (sub_nonneg.mpr xl) (sub_nonneg.mpr yl)
    have gap := mul_pos (sub_pos.mpr lt) (show 0<h+x+y-d by linarith only [dp,room,xl,yl])
    dsimp only [E,H] at win; nlinarith only [gap,win,slack]
  have fixed (good : ok H) : ∀ i<m,(L i=d ∧ R i=h-d) ∨ (L i=h-d ∧ R i=d) := by
    have lower i (hi : i∈range m) := local' _ _ (minGap i (mem_range.mp hi)).1
      (minGap i (mem_range.mp hi)).2 (good.1 i (mem_range.mp hi))
    have sums : (∑ _i∈range m,h)=∑ i∈range m,(L i+R i) := by rw [span]; simp
    have all := (sum_eq_sum_iff_of_le lower).mp sums
    intro i hi; have total := all i (mem_range.mpr hi); have w := good.1 i hi
    have bound := minGap i hi
    have zero : (L i-d)*(R i-d)=0 := by
      apply le_antisymm _ (mul_nonneg (sub_nonneg.mpr bound.1) (sub_nonneg.mpr bound.2))
      dsimp only [H,E] at w; rw [total] at w; linarith only [w]
    rcases mul_eq_zero.mp zero with l|r
    · exact Or.inl ⟨sub_eq_zero.mp l,by linarith only [l,total]⟩
    · exact Or.inr ⟨by linarith only [r,total],sub_eq_zero.mp r⟩
  constructor
  · intro q more pass; have good : ok H := ⟨fun i hi => more.le.trans (pass.1 i hi),
      fun i hi => more.le.trans (pass.2 i hi)⟩
    have w := pass.1 0 mn; rcases fixed good 0 mn with ⟨l,r⟩|⟨l,r⟩ <;> rw [l,r] at w
    all_goals dsimp only [E,H] at w more; linarith only [w,more]
  · constructor
    · intro good; refine ⟨fixed good,?_⟩; intro i hi; have w := good.2 i hi
      rcases fixed good i (by omega) with ⟨l,r⟩|⟨l,r⟩ <;>
        rcases fixed good (i+1) hi with ⟨u,v⟩|⟨u,v⟩ <;> rw [l,u] <;> try linarith only [room]
      rw [r,u] at w; dsimp only [E,H] at w
      nlinarith only [w,mul_pos (show 0<h-2*d by linarith only [room])
        (show 0<h+d by linarith only [dp,room])]
    · rintro ⟨blocks,order⟩; constructor
      · intro i hi; rcases blocks i hi with ⟨l,r⟩|⟨l,r⟩ <;>
          rw [l,r] <;> dsimp only [H,E] <;> linarith
      · intro i hi; have o := order i hi
        rcases blocks i (by omega) with ⟨l,r⟩|⟨l,r⟩ <;>
          rcases blocks (i+1) hi with ⟨u,v⟩|⟨u,v⟩ <;> rw [r,u] <;> rw [l,u] at o
        all_goals
          dsimp only [H,E]
          nlinarith only [o,room,mul_pos (show 0<h-2*d by linarith only [room])
            (show 0<2*h-d by linarith only [room,dp])]

end InformationTheory
