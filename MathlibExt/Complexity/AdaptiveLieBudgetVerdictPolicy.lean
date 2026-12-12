/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Image
public import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic

/-! # Adaptive verdicts with a per-candidate budget of adversarial answers -/

@[expose] public section
namespace LiePolicy
open Finset

/-- **A binary policy either announces a verdict or asks a fixed table column at its current node.**
Repeated queries are allowed. Each outgoing edge corresponds to an adversary's reported
answer, which need not agree with that row of the table.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 11, decision trees, pp. 211–212,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source describes adaptive binary
decision trees. Defined here. -/
inductive Policy (Q : Type*) where
  | say (b : Bool) | ask (q : Q) (no yes : Policy Q)

/-- **Worst-case policy depth counts the questions on a longest path to a verdict.**

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 11, decision trees, pp. 211–212,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The book measures decision tree depth.
Defined here. -/
def depth {Q : Type*} : Policy Q → Nat
  | .say _ => 0 | .ask _ l r => max (depth l) (depth r)+1

/-- **A run records the announced verdict and exact number of lies along that path.**
The secret fixes the truthful answer at each visited node. Lies are charged individually,
including on repeated questions.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 11, decision trees, pp. 211–212,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source gives decision-tree
evaluation. Defined here. -/
inductive Run {X Q : Type*} (table : Q → X → Bool) (x : X) : Policy Q → Bool → Nat → Prop where
  | done (b) : Run table x (.say b) b 0
  | no {q l r b n} : Run table x l b n → Run table x (.ask q l r) b (n+(table q x).toNat)
  | yes {q l r b n} : Run table x r b n → Run table x (.ask q l r) b (n+(!table q x).toNat)

/-- **A correct policy is right on every affordable path for every remaining possible secret.**
The finite pool lists row/budget pairs. More than one allowance for the same secret is
permitted; an empty pool imposes no restrictions.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 11, decision trees, pp. 211–212,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source supplies Boolean decisions
on inputs. Defined here. -/
def Correct {X Q : Type*} (table : Q → X → Bool) (v : X → Bool) (S : Finset (X × Nat))
    (t : Policy Q) := ∀ p ∈ S,∀ b n,Run table p.1 t b n → n≤p.2 → b=v p.1

/-- **An answer retains consistent candidates and spends one allowance on a mismatch.**
A candidate having no allowance left cannot survive an inconsistent report.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 11, decision trees, pp. 211–212,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The text supplies table queries at a
decision node. Defined here. -/
def after {X Q : Type*} [DecidableEq X] (table : Q → X → Bool) (S : Finset (X × Nat))
    (q : Q) (b : Bool) :=
  (S.filter (fun p => (decide (table q p.1≠b)).toNat≤p.2)).image
    (fun p => (p.1,p.2-(decide (table q p.1≠b)).toNat))

/-- **The bounded-depth test either stops on one shared verdict or finds two winning successors.**
The questions are taken from the specified finite set, represented by the finite query
type. A different continuation may be used after each answer.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 11, decision trees, pp. 211–212,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The book gives the binary decision
model. Defined here. -/
def win {X Q : Type*} [DecidableEq X] [Fintype Q] (table : Q → X → Bool) (v : X → Bool) :
    Nat → Finset (X × Nat) → Bool
  | 0,S => decide (∃ b : Bool,∀ p ∈ S,v p.1=b)
  | n+1,S => decide (∃ b : Bool,∀ p ∈ S,v p.1=b) ||
      decide (∃ q,win table v n (after table S q false) && win table v n (after table S q true))

/-- **The recurrence is true exactly when a robust verdict policy exists within the depth bound.**
Both branches of each question are checked against actual lie counts, not against an
average over answers. A false result excludes every policy of that depth; a true one
provides a policy correct for the whole supplied candidate pool.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 11, decision trees, pp. 211–212,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source defines adaptive query
trees. Proved here. -/
theorem exact {X Q : Type*} [DecidableEq X] [Fintype Q] (table : Q → X → Bool) (v : X → Bool)
    (d : Nat) (S : Finset (X × Nat)) : win table v d S=true ↔
      ∃ t : Policy Q,depth t≤d ∧ Correct table v S t := by
  have endLaw (U : Finset (X × Nat)) (b) : Correct table v U (.say b) ↔ ∀ p ∈ U,v p.1=b := by
    constructor
    · intro h p m; exact (h p m b 0 (.done _) (Nat.zero_le _)).symm
    · intro h p m z k run _; cases run; exact (h p m).symm
  have split (U q l r) : Correct table v U (.ask q l r) ↔
      Correct table v (after table U q false) l ∧ Correct table v (after table U q true) r := by
    have cost (x b : Bool) : (decide (x≠b)).toNat=if b then (!x).toNat else x.toNat := by
      cases x <;> cases b <;> rfl
    constructor
    · intro h; constructor <;> intro p m b k run lim <;>
        obtain ⟨z,zU,rfl⟩ := mem_image.mp m <;> obtain ⟨zU,budget⟩ := mem_filter.mp zU
      · simp only [cost,Bool.false_eq_true,ite_false] at budget lim
        exact h z zU b _ (.no run) (by omega)
      · simp only [cost,ite_true] at budget lim; exact h z zU b _ (.yes run) (by omega)
    · rintro ⟨ln,rn⟩ p pm b n run le; cases run with
      | no sub => apply ln _ (mem_image.mpr ⟨p,mem_filter.mpr ⟨pm,?_⟩,rfl⟩) _ _ sub <;>
                    simp only [cost,Bool.false_eq_true,ite_false] <;> omega
      | yes sub => apply rn _ (mem_image.mpr ⟨p,mem_filter.mpr ⟨pm,?_⟩,rfl⟩) _ _ sub <;>
                     simp only [cost,ite_true] <;> omega
  induction d generalizing S with
  | zero => simp only [win,decide_eq_true_eq]; constructor
            · rintro ⟨b,h⟩; exact ⟨.say b,le_rfl,(endLaw S b).2 h⟩
            · rintro ⟨t,h,ok⟩; cases t with
              | say b => exact ⟨b,(endLaw ..).1 ok⟩
              | ask => simp [depth] at h
  | succ d ih => simp only [win,Bool.or_eq_true,decide_eq_true_eq,Bool.and_eq_true,ih]; constructor
                 · rintro (⟨b,h⟩|⟨q,⟨l,ll,cl⟩,r,rr,cr⟩)
                   · exact ⟨.say b,Nat.zero_le _,(endLaw ..).2 h⟩
                   · exact ⟨.ask q l r,by simp [depth,ll,rr],(split ..).2 ⟨cl,cr⟩⟩
                 · rintro ⟨t,h,c⟩; cases t with
                   | say b => exact Or.inl ⟨b,(endLaw ..).1 c⟩
                   | ask q l r => have cap : max (depth l) (depth r)≤d := Nat.le_of_succ_le_succ h
                                  exact Or.inr ⟨q,⟨l,(le_max_left ..).trans cap,((split ..).1 c).1⟩,
                                    r,(le_max_right ..).trans cap,((split ..).1 c).2⟩

end LiePolicy
