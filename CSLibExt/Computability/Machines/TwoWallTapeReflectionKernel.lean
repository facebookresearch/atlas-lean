/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Int.Basic
import Mathlib.Tactic

/-! # Two-wall reflection for finite tape-head traces -/

@[expose] public section
namespace StripBridge

/-- **The strip kernel counts unit-step traces that never leave the allowed tape segment.**
The terminal address is the last argument. At the two ends a forbidden predecessor
contributes zero. Start and finish addresses are ordinary integers.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, a head taking unit tape steps, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies unit head motions. The surviving trace count is local. Defined here. -/
def strip (w a : Int) : Nat → Int → Int
  | 0,b => if 0 ≤ b ∧ b ≤ w ∧ b=a then 1 else 0
  | t+1,b => if 0 ≤ b ∧ b ≤ w then strip w a t (b-1)+strip w a t (b+1) else 0

/-- **On a ring the two last directions are counted even when they come from the same residue.**
An integer displacement denotes its residue modulo the given circumference.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, a head taking unit tape steps, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies the step alphabet. The periodic count is local. Defined here. -/
def ringCount (m : Int) : Nat → Int → Int
  | 0,b => if m ∣ b then 1 else 0 | t+1,b => ringCount m t (b-1)+ringCount m t (b+1)

/-- **Two unrestricted counts on the doubled ring give the confined endpoint multiplicity.**
For interior addresses from zero through the segment width, subtract the free kernel
from the reflected source from the free kernel from the actual source. The difference
vanishes at both excluded walls. The identities apply at every finite clock without
any tail estimate or infinite sum over image sources.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, a head taking unit tape steps, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text supplies
the head motion. The two-wall counting identity is local. Proved here. -/
theorem reflect (w a : Int) (lo : 0 ≤ a) (hi : a ≤ w) :
    let m := 2*(w+2)
    (∀ t,∀ b,-1 ≤ b → b ≤ w+1 →
      strip w a t b=ringCount m t (b-a)-ringCount m t (b+a+2)) ∧
      ∀ t,ringCount m t (-1-a)=ringCount m t (-1+a+2) ∧
        ringCount m t (w+1-a)=ringCount m t (w+1+a+2) := by
  intro m
  have pos : 0<m := by dsimp [m]; omega
  have per t x : ringCount m t (x+m)=ringCount m t x := by
    induction t generalizing x with
    | zero => simp [ringCount,dvd_add_self_right]
    | succ t ih => simp only [ringCount,show x+m-1=(x-1)+m by ring,show x+m+1=(x+1)+m by ring,ih]
  have sym t x : ringCount m t (-x)=ringCount m t x := by
    induction t generalizing x with
    | zero => simp [ringCount]
    | succ t ih =>
      simp only [ringCount,show -x-1= -(x+1) by ring,show -x+1= -(x-1) by ring,ih]; omega
  have walls t : ringCount m t (-1-a)=ringCount m t (-1+a+2) ∧
      ringCount m t (w+1-a)=ringCount m t (w+1+a+2) := by
    constructor
    · rw [show -1-a= -(-1+a+2) by ring,sym]
    · rw [show w+1+a+2= -(w+1-a)+m by dsimp [m]; ring,per,sym]
  have small {x : Int} (l : -m<x) (u : x<m) : m ∣ x ↔ x=0 := by
    refine ⟨?_,fun e => e ▸ dvd_zero _⟩; rintro ⟨j,rfl⟩; rcases lt_trichotomy j 0 with n|rfl|p
    · have h : j ≤ -1 := by omega
      have := mul_le_mul_of_nonneg_left h pos.le; nlinarith
    · ring
    · have h : 1 ≤ j := by omega
      have := mul_le_mul_of_nonneg_left h pos.le; nlinarith
  refine ⟨?_,walls⟩; intro t; induction t with
  | zero =>
    intro b l u
    have ab := small (x:=b-a) (by dsimp [m]; omega) (by dsimp [m]; omega)
    have neg := small (x:=b+a+2) (by dsimp [m]; omega) (by dsimp [m]; omega)
    simp only [strip,ringCount,ab,neg]; split_ifs <;> omega
  | succ t ih =>
    intro b l u; by_cases inside : 0 ≤ b ∧ b ≤ w
    · rw [strip,ite_eq_left inside,ih (b-1) (by omega) (by omega),ih (b+1) (by omega) (by omega)]
      simp only [ringCount]; rw [show b-1-a=b-a-1 by ring,show b+1-a=b-a+1 by ring,
        show b-1+a+2=b+a+2-1 by ring,show b+1+a+2=b+a+2+1 by ring]; ring
    · rw [strip,ite_eq_right inside]; obtain e|e : b= -1 ∨ b=w+1 := by omega
      · subst b; rw [(walls (t+1)).1]; ring
      · subst b; rw [(walls (t+1)).2]; ring

end StripBridge
