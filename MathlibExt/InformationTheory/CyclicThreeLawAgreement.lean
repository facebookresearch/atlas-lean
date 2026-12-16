/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

namespace InformationTheory
open Finset

/-- **Joint agreement region of three uniform laws on a cycle.**
The first variable is uniform on the labels $A,B$, the second on $B,C$, and the third on
$C,A$. The three pair-agreement probabilities $x,y,z$ are jointly attainable exactly when
their sum is at most one and each is at most the sum of the other two. In particular the
best attainable minimum of the three probabilities is $1/3$, although any single pair
can agree with probability $1/2$. In each pair of labels the bit `true` selects the second.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, §7.3, Theorem 7.7(b), (7.20), p. 122 and proof on p. 123:
on a finite alphabet, total variation is the least mismatch probability over couplings.
Proved here: the three-law compatibility region and the balanced optimum.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem cyclic_three_law_agreement :
    let ok := fun (p : Bool → Bool → Bool → ℝ) => (∀ a b c,0 ≤ p a b c) ∧
      (∑ a, ∑ b, ∑ c,p a b c)=1 ∧ (∑ b,∑ c,p true b c)=1/2 ∧
      (∑ a,∑ c,p a true c)=1/2 ∧ (∑ a,∑ b,p a b true)=1/2
    let possible := fun x y z : ℝ => ∃ p, ok p ∧ (∑ c,p true false c)=x ∧
      (∑ a,p a true false)=y ∧ (∑ b,p false b true)=z
    (∀ x y z, possible x y z ↔ x+y+z ≤ 1 ∧ x≤y+z ∧ y≤z+x ∧ z≤x+y) ∧
      IsGreatest {v | ∃ x y z,possible x y z ∧ v=min x (min y z)} (1/3) := by
  intro ok possible
  have region x y z : possible x y z ↔ x+y+z ≤ 1 ∧ x≤y+z ∧ y≤z+x ∧ z≤x+y := by
    constructor
    · rintro ⟨p,⟨nn,m,a,b,c⟩,u,v,w⟩; simp only [Fintype.sum_bool] at m a b c u v w
      have h₀ := nn false false false; have h₁ := nn false false true
      have h₂ := nn false true false; have h₃ := nn false true true
      have h₄ := nn true false false; have h₅ := nn true false true
      have h₆ := nn true true false; have h₇ := nn true true true
      constructor <;> (repeat' constructor) <;> linarith
    · rintro ⟨s,u,v,w⟩
      let p := fun a b c : Bool => if a=b ∧ b=c then (1-x-y-z)/2 else
        if b=c then (x+z-y)/2 else if a=c then (x+y-z)/2 else (y+z-x)/2
      refine ⟨p,⟨?_,?_,?_,?_,?_⟩,?_,?_,?_⟩
      · intro a b c; cases a <;> cases b <;> cases c <;> simp [p] <;> linarith
      all_goals simp [p]; ring
  refine ⟨region,⟨⟨1/3,1/3,1/3,(region _ _ _).mpr (by norm_num),by norm_num⟩,?_⟩⟩
  rintro _ ⟨x,y,z,h,rfl⟩; have s := ((region _ _ _).mp h).1
  have a := min_le_left x (min y z)
  have b := (min_le_right x (min y z)).trans (min_le_left y z)
  have c := (min_le_right x (min y z)).trans (min_le_right y z); linarith

end InformationTheory
