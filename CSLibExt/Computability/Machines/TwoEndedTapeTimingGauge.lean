/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Order.Group.Abs
public import Mathlib.Algebra.Order.Group.Int
import Mathlib.Tactic

/-! # Tape geometry with different read and write endpoint charges -/

@[expose] public section
namespace SeekGauge

/-- **The directed timing adds departure and arrival charges to the tape distance.**
The diagonal is measured too, and has no travel component.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, addressed tape cells and local moves, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source gives a
unit-step head. The endpoint charge model is local. Defined here. -/
def time {I : Type*} (x s t : I → Int) (i j : I) := s i+|x i-x j|+t j

/-- **Complete directed timings identify the tape up to a rigid motion and opposite charge shifts.**
Subtract both diagonal readings from a round trip to recover twice each address
distance. Two different anchor locations fix all oriented offsets up to reversal;
when every marker is co-located, translation alone suffices. Absolute charge levels
are not identifiable, but all sender differences and all receiver differences are.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, addressed tape cells and local moves, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text supplies
integer addresses. The timing inverse is local. Proved here. -/
theorem identify {I : Type*} (o : I) (x s t y u v : I → Int) :
    time x s t=time y u v ↔ (∃ h : Int,(∀ i,y i=x i+h) ∨ ∀ i,y i=h-x i) ∧
      ∃ c : Int,(∀ i,u i=s i+c) ∧ ∀ i,v i=t i-c := by
  have turn (a b : Int) : |a-b|=|b-a| := abs_sub_comm ..
  constructor
  · intro same; have eq i j := congrFun (congrFun same i) j
    have diag i : s i+t i=u i+v i := by simpa [time] using eq i i
    have dist i j : |x i-x j|=|y i-y j| := by
      have l := eq i j; have r := eq j i; dsimp [time] at l r
      rw [turn (x j),turn (y j)] at r; have := diag i; have := diag j; omega
    have either (a b : Int) (h : |a|=|b|) : a=b ∨ a= -b := by
      rw [abs_eq_max_neg,abs_eq_max_neg] at h; omega
    have rel i := either _ _ (dist i o)
    constructor
    · by_cases e : ∀ i,x i=x o
      · refine ⟨y o-x o,Or.inl ?_⟩; intro i; have := e i; have := rel i; omega
      · push Not at e; obtain ⟨a,ne⟩ := e
        rcases rel a with l|r
        · refine ⟨y o-x o,Or.inl ?_⟩; intro i
          have p := either _ _ (dist i a); have q := rel i; omega
        · refine ⟨y o+x o,Or.inr ?_⟩; intro i
          have p := either _ _ (dist i a); have q := rel i; omega
    · have h i j : s i+t j=u i+v j := by have p := eq i j; dsimp [time] at p; rw [dist] at p; omega
      exact ⟨u o-s o,fun i => by have := h i o; have := h o o; omega,
        fun i => by have := h o i; omega⟩
  · rintro ⟨⟨h,geo⟩,c,l,r⟩; funext i j; dsimp [time]; rw [l,r]; rcases geo with p|p
    · rw [p,p,show x i+h-(x j+h)=x i-x j by omega]; omega
    · rw [p,p,show h-x i-(h-x j)=x j-x i by omega,turn (x j)]; omega

end SeekGauge
