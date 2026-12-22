/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-! # Leaf capacity with bounded depth and a bounded number of wrong turns -/

@[expose] public section
namespace WrongTurns
open Finset

/-- **A predicted fork has a preferred child first and an alternative child second.**
Any local choice of a preferred answer can be represented by ordering those two children.
Only following the second child incurs one mistake. Leaves end the path immediately.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 11, decision trees, pp. 211–212,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The book defines binary decision trees.
Defined here. -/
inductive Tree where
  | leaf | fork (preferred alternative : Tree)
  deriving DecidableEq

/-- **Path budgets record the greatest depth, the greatest mistake count and the leaf count.**
The two maxima may be attained on different paths.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 11, decision trees, pp. 211–212,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The text gives root-to-leaf decisions.
Defined here. -/
def stats : Tree → Nat × Nat × Nat
  | .leaf => (0,0,1)
  | .fork l r => (max (stats l).1 (stats r).1+1,
      max (stats l).2.1 ((stats r).2.1+1),(stats l).2.2+(stats r).2.2)

/-- **The admitted count includes only leaves reached within both budgets.**
A leaf reached strictly before the depth bound counts once, not once for every extension.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 11, decision trees, pp. 211–212,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source supplies the binary query
model. Defined here. -/
def admitted : Nat → Nat → Tree → Nat
  | _,_,.leaf => 1 | 0,_,.fork _ _ => 0
  | d+1,0,.fork l _ => admitted d 0 l
  | d+1,k+1,.fork l r => admitted d (k+1) l+admitted d k r

/-- **A capacity-attaining tree stops whenever either remaining budget is exhausted.**

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 11, decision trees, pp. 211–212,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The book supplies binary tree paths.
Defined here. -/
def extremal : Nat → Nat → Tree
  | 0,_ => .leaf | _+1,0 => .leaf
  | d+1,k+1 => .fork (extremal d (k+1)) (extremal d k)

/-- **The sharp leaf capacity is the sum of the first $k+1$ binomial coefficients at depth $d$.**
This bounds even the admitted leaves of a tree having other, over-budget paths. A tree
attaining the bound can meet both limits on every path. With no mistake allowance it
has one leaf; when the allowance is at least the depth the full tree is permitted.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 11, decision trees, pp. 211–212,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source defines binary decision
trees. Proved here. -/
theorem capacity (d k : Nat) :
    let cap := fun n h => ∑ j ∈ range (h+1),n.choose j
    (∀ t,admitted d k t≤cap d k) ∧
    (∀ t,(stats t).1≤d → (stats t).2.1≤k → admitted d k t=(stats t).2.2) ∧
    (stats (extremal d k)).1≤d ∧ (stats (extremal d k)).2.1≤k ∧
      (stats (extremal d k)).2.2=cap d k := by
  intro cap
  have nil (n : Nat) : cap n 0=1 := by simp [cap]
  have base (h : Nat) : cap 0 h=1 := by dsimp [cap]; rw [sum_range_succ']; simp
  have step (n h : Nat) : cap (n+1) (h+1)=cap n (h+1)+cap n h := by
    dsimp [cap]; rw [sum_range_succ' (fun j => (n+1).choose j) (h+1)]
    simp only [Nat.choose_succ_succ,sum_add_distrib,Nat.choose_zero_right]
    rw [sum_range_succ' (fun j => n.choose j) (h+1)]; simp; omega
  have pos (n h : Nat) : 1≤cap n h := by dsimp [cap]; rw [sum_range_succ']; simp
  have bound (n h : Nat) (t : Tree) : admitted n h t≤cap n h := by
    induction t generalizing n h with
    | leaf => cases n <;> cases h <;> apply pos
    | fork l r il ir => cases n with
      | zero => exact Nat.zero_le _
      | succ n => cases h with
        | zero => simpa [admitted,nil] using il n 0
        | succ h => rw [admitted,step]; exact Nat.add_le_add (il ..) (ir ..)
  have all (t : Tree) (n h : Nat) (dep : (stats t).1≤n) (err : (stats t).2.1≤h) :
      admitted n h t=(stats t).2.2 := by
    induction t generalizing n h with
    | leaf => cases n <;> cases h <;> rfl
    | fork l r il ir => cases n <;> cases h <;> simp [stats] at dep err
                        simp_all [admitted,stats]
  have exactTree (n h : Nat) : (stats (extremal n h)).1≤n ∧ (stats (extremal n h)).2.1≤h ∧
      (stats (extremal n h)).2.2=cap n h := by
    induction n generalizing h with
    | zero => simp [extremal,stats,base]
    | succ n ih => cases h with
      | zero => simp [extremal,stats,nil]
      | succ h => obtain ⟨a,b,c⟩ := ih (h+1); obtain ⟨u,v,w⟩ := ih h
                  simp [extremal,stats,step,c,w]; omega
  exact ⟨bound d k,fun t => all t d k,exactTree d k⟩

end WrongTurns
