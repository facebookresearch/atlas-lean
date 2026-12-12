/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.List.Nodup
import Mathlib.Tactic

/-! # Counting continuations after an adaptive random-tape stop -/

@[expose] public section
namespace UnreadCoins

/-- **A finite coin program may return a label or request another fair bit.**
Branches need not have the same depth. The labels at two leaves are allowed to agree;
conditioning on a label does not reveal which path was taken.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, alternative random-tape definition, pp. 116–117,
<https://theory.cs.princeton.edu/complexity/book.pdf>. This represents the part of a
fixed-input computation that consumes random bits. -/
inductive Tree (A : Type*) where
  | stop (a : A) | flip (l r : Tree A)

/-- **Interpret the program on a tape and return the label and the still unread suffix.**
Running out of bits at a branch reports failure, not a label. Stopping does not inspect
any remaining bit, even when different continuations would lead to different later work.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, alternative random-tape definition, pp. 116–117,
<https://theory.cs.princeton.edu/complexity/book.pdf>. This instantiates deterministic
computation with an explicit finite random string. -/
def run {A : Type*} : Tree A → List Bool → Option (A × List Bool)
  | .stop a,s => some (a,s) | .flip _ _,[] => none
  | .flip l r,b::s => run (if b then r else l) s

/-- **Generate all binary tapes of a prescribed length.**
Each tape is included once; placing a zero or one at the front partitions a nonempty
length layer into two disjoint copies of the previous layer.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, alternative random-tape definition, pp. 116–117,
<https://theory.cs.princeton.edu/complexity/book.pdf>. These are the equiprobable strings used
in the finite random-tape interpretation. -/
def tapes : Nat → List (List Bool)
  | 0 => [[]] | n+1 => (tapes n).map (false::·) ++ (tapes n).map (true::·)

/-- **Count leaves of the requested label at exactly the given depth.**
A matching label at an earlier depth does not count again at later depths. This count
refers to completed decision prefixes, not to padded full tapes.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, alternative random-tape definition, pp. 116–117,
<https://theory.cs.princeton.edu/complexity/book.pdf>. This statistic is derived for the
adaptive stops of the finite model. -/
def prefixes {A : Type*} [DecidableEq A] (a : A) : Tree A → Nat → Nat
  | .stop b,0 => (decide (b=a)).toNat | .stop _,_+1 => 0 | .flip _ _,0 => 0
  | .flip l r,n+1 => prefixes a l n+prefixes a r n

/-- **Every unread suffix of a fixed length has the same multiplicity at a given stop label.**
With $d$ consumed bits, the common multiplicity equals the number of matching leaves at
depth $d$. It can be zero. Thus, whenever this stopping event has positive probability,
the remaining bits conditioned on both the label and their number are exactly uniform.
No independence across different remaining lengths is asserted.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, alternative random-tape definition, pp. 116–117,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source views random computation as
deterministic on random input. The exact suffix-fiber identity is proved here for a finite
program that can stop adaptively. -/
theorem fibers {A : Type*} [DecidableEq A] (T : Tree A) (a : A) (z : List Bool) (d : Nat) :
    let n := d+z.length
    (tapes n).Nodup ∧ (tapes n).length=2^n ∧
      ((tapes n).filter (fun w => decide (run T w=some (a,z)))).length=prefixes a T d := by
  have allT (n : Nat) : (tapes n).Nodup ∧ (tapes n).length=2^n ∧
      ∀ w, w ∈ tapes n ↔ w.length=n := by
    induction n with
    | zero => simp [tapes]
    | succ n ih =>
      refine ⟨by simp [tapes,List.nodup_append,List.Nodup.map List.cons_injective,ih.1],
        by simp [tapes,ih.2.1,pow_succ]; omega,?_⟩
      intro w; cases w with | nil => simp [tapes] | cons b w => cases b <;> simp [tapes,ih.2.2]
  have lengthBound (t : Tree A) (w u : List Bool) (r : run t w=some (a,u)) : u.length≤w.length := by
    induction t generalizing w with
    | stop b => simp [run] at r; grind
    | flip l r il ir => cases w with
      | nil => simp [run] at r
      | cons b w => cases b <;> simp [run] at * <;> grind
  have zeroFork (l r : Tree A) (w : List Bool) (same : w.length=z.length) :
      run (.flip l r) w≠some (a,z) := by
    cases w with
    | nil => simp [run]
    | cons b w =>
      intro eq; have less := lengthBound (if b then r else l) w z eq; simp at same; omega
  dsimp only; refine ⟨(allT _).1,(allT _).2.1,?_⟩
  induction T generalizing d with
  | stop b =>
    by_cases eq : b=a
    · subst b; cases d with
      | zero => simp [run,List.filter_eq,prefixes,List.count_eq_one_of_mem (allT _).1
                  (((allT _).2.2 z).2 rfl)]
      | succ d => have no : z ∉ tapes (d+1+z.length) := by rw [(allT _).2.2]; omega
                  simp [run,List.filter_eq,prefixes,List.count_eq_zero_of_not_mem no]
    · cases d <;> simp [run,eq,prefixes]
  | flip l r il ir => cases d with
    | zero =>
      simp only [Nat.zero_add,prefixes,List.length_eq_zero_iff,List.filter_eq_nil_iff,
        decide_eq_true_eq]; intro w hw; exact zeroFork l r w (((allT _).2.2 w).1 hw)
    | succ d => rw [Nat.succ_add]; simp [tapes,List.filter_map,Function.comp_def,run,
        prefixes,il d,ir d]

end UnreadCoins
