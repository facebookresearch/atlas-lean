/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Two prescribed coordinates of a hybrid difference profile

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.3, telescoping hybrids, p. 226. Vadhan telescopes adjacent hybrid differences. The
two-coordinate feasibility region with a local variation cap is proved here.
-/

@[expose] public section
namespace MathlibExt.Probability.PairedHybridIncrementRegion
open Finset

/-- **Variation cap for a profile of signed hybrid differences indexed by location.**
For every pair of labels, the absolute difference of their values is at most $c$ times the
distance between their positions, for an arbitrary real $c$. The theorem below assumes $c\ge 0$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.3, telescoping hybrids, p. 226. Vadhan uses adjacent differences of hybrid tests. The
restriction on variation of the differences is defined here. -/
def smooth {I : Type*} (p f : I → ℝ) (c : ℝ) := ∀ i j, f i-f j ≤ c*|p i-p j|

/-- **Two prescribed increments and the endpoint drift have an exact feasible region.**
Take a finite family of labeled increments, with possibly repeated positions on a
line, and anchor two of their values. For a nonnegative variation cap the anchors must
be compatible. The possible sums fill the closed interval between the sums of the
largest lower cones and smallest upper cones. These are constraints on signed increments;
no separate bounds on prefix acceptance probabilities are assumed.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.3, telescoping hybrids, p. 226. Vadhan telescopes successive differences of hybrid acceptance.
The exact two-anchor projection under local variation is derived here. -/
theorem region {I : Type*} [Fintype I] (p : I → ℝ) (i j : I) (a b c T : ℝ) (hc : 0 ≤ c) :
    let d := fun k l ↦ c*|p k-p l|
    let lo := fun k ↦ max (a-d k i) (b-d k j)
    let hi := fun k ↦ min (a+d k i) (b+d k j)
    (∃ f : I → ℝ,smooth p f c ∧ f i=a ∧ f j=b ∧ ∑ k,f k=T) ↔
      |a-b|≤d i j ∧ (∑ k,lo k)≤T ∧ T≤∑ k,hi k := by
  intro d lo hi
  have sym k l : d k l=d l k := by dsimp [d]; rw [abs_sub_comm]
  have diag k : d k k=0 := by simp [d]
  have tri k l m : d k m≤d k l+d l m := by
    have h := mul_le_mul_of_nonneg_left (abs_sub_le (p k) (p l) (p m)) hc
    dsimp only [d]; linarith only [h]
  constructor
  · rintro ⟨f,h,fi,fj,rfl⟩
    have bound k l : f k-f l≤d k l := h k l
    have atSite k : lo k≤f k ∧ f k≤hi k := by
      dsimp only [lo,hi]; rw [max_le_iff,le_min_iff]; have s := bound i k; have t := bound j k
      rw [sym i k] at s; rw [sym j k] at t
      have u := bound k i; have v := bound k j; constructor <;> constructor <;> linarith
    refine ⟨abs_le.mpr ?_,sum_le_sum (fun k _ ↦ (atSite k).1),sum_le_sum (fun k _ ↦ (atSite k).2)⟩
    have s := bound i j; have t := bound j i; rw [sym j i] at t; constructor <;> linarith
  · rintro ⟨h,s,t⟩; obtain ⟨l,r⟩ := abs_le.mp h
    have anchors : lo i=a ∧ lo j=b ∧ hi i=a ∧ hi j=b := by
      dsimp only [lo,hi]; rw [diag,diag,sym j i]; simp only [sub_zero,add_zero]
      exact ⟨max_eq_left (by linarith),max_eq_right (by linarith),
        min_eq_left (by linarith),min_eq_right (by linarith)⟩
    have controls : smooth p lo c ∧ smooth p hi c := by
      constructor <;> intro k l
      all_goals
        change _≤d k l
        have u := tri k l i; have v := tri k l j; have w := tri l k i; have z := tri l k j
        rw [sym l k] at w z; dsimp only [lo,hi]; grind
    let L := ∑ k,lo k; let H := ∑ k,hi k
    by_cases eq : L=H
    · exact ⟨lo,controls.1,anchors.1,anchors.2.1,(show L=T by linarith)⟩
    have lt : L<H := lt_of_le_of_ne (s.trans t) eq
    let u := (T-L)/(H-L)
    have u0 : 0≤u := div_nonneg (sub_nonneg.mpr s) (sub_pos.mpr lt).le
    have u1 : u≤1 := (div_le_one (sub_pos.mpr lt)).mpr (by change T-L≤H-L; linarith only [t])
    refine ⟨fun k ↦ (1-u)*lo k+u*hi k,?_,?_,?_,?_⟩
    · intro k l; have q := mul_le_mul_of_nonneg_left (controls.1 k l) (sub_nonneg.mpr u1)
      have r := mul_le_mul_of_nonneg_left (controls.2 k l) u0
      linear_combination (norm := linarith) q+r
    · change (1-u)*lo i+u*hi i=a; rw [anchors.1,anchors.2.2.1]; ring
    · change (1-u)*lo j+u*hi j=b; rw [anchors.2.1,anchors.2.2.2]; ring
    · rw [sum_add_distrib,← mul_sum,← mul_sum]; change (1-u)*L+u*H=T
      dsimp only [u]; field_simp [(sub_pos.mpr lt).ne']; ring

end MathlibExt.Probability.PairedHybridIncrementRegion
