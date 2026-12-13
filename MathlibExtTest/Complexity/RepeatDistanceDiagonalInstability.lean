/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.RepeatDistanceDiagonalInstability
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

-- Derive both kernels on a unit length component, without using the inverse
-- theorem. A positive oriented gap d in L slots has L-d placements. In the
-- two independent audits these placement counts multiply; the second gap can
-- be one smaller. Check the triple-prefix model for every gap and length offset.
example (d j : ℕ) :
    let count := fun (l h : ℕ) => ((range l).filter (fun i => i+h<l)).card
    let S := fun (a : ℕ → ℕ) n => ∑ i∈range (n+1),a i
    let e := fun i : ℕ => if i=0 then 1 else 0
    let Z := S (S (S e)); let l := d+j+2
    count l d*count l d=Z (j+1)+Z j ∧ count l d*count l (d+1)=2*Z j := by
  intro count S e Z l
  have hits x h : count x h=x-h := by
    have s : (range x).filter (fun i => i+h<x)=range (x-h) := by ext i; simp; omega
    dsimp only [count]; rw [s,card_range]
  have one n : S e n=1 := by simp [S,e]
  have two n : S (S e) n=n+1 := by dsimp only [S] at one ⊢; simp_rw [one]; simp
  have three n : 2*Z n=(n+1)*(n+2) := by
    induction n with
    | zero => norm_num [Z,S,e]
    | succ n ih =>
      change 2*(∑ i∈range (n+1+1),S (S e) i)=_
      rw [sum_range_succ,two]; change 2*(Z n+(n+1+1))=_; nlinarith only [ih]
  rw [hits,hits]; dsimp only [l]; rw [show d+j+2-d=j+2 by omega,show d+j+2-(d+1)=j+1 by omega]
  exact ⟨by nlinarith only [three (j+1),three j],by nlinarith only [three j]⟩
