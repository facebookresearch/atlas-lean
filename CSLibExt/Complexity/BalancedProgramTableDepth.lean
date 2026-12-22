/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic

/-! # Balanced Boolean entry formulas for deterministic program tables -/

@[expose] public section
namespace LayerTables

/-- **A fan-in-two Boolean formula with input-dependent atomic tests.**
A leaf asks one supplied input predicate. Formula depth counts only AND and OR gates
above leaves. Any cost of evaluating the elementary layer tests must be added separately.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 13 exercises, Exercise 8, p. 253,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The predicate-leaf model is introduced
here: its leaves are arbitrary supplied input predicates, whereas the book's circuits take input
bits (Def. 6.1, p. 102); the exercise does not supply this model. -/
inductive Form (X : Type*) where
  | atom (test : X → Bool) | both (l r : Form X) | either (l r : Form X)

/-- **Evaluate a table-entry formula on an input.**
Both child entries must hold at a conjunction; either suffices at a disjunction.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 13 exercises, Exercise 8, p. 253,
<https://theory.cs.princeton.edu/complexity/book.pdf>. This interprets the Boolean connectives
used to compose the layer relations. -/
def eval {X : Type*} : Form X → X → Bool
  | .atom f,x => f x | .both l r,x => eval l x && eval r x | .either l r,x => eval l x || eval r x

/-- **Measure binary connective depth.**
Atomic table entries have depth zero in this model.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 13 exercises, Exercise 8, p. 253,
<https://theory.cs.princeton.edu/complexity/book.pdf>. This is the gate-depth accounting for
the balanced construction. -/
def depth {X : Type*} : Form X → Nat
  | .atom _ => 0 | .both l r | .either l r => max (depth l) (depth r)+1

/-- **Disjoin formulas over all possible middle labels in exactly one level per label bit.**
A $b$-bit state space has $2^b$ labels. Split candidates by the leading bit and disjoin
the two halves instead of testing states in a sequential chain.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 13 exercises, Exercise 8, p. 253,
<https://theory.cs.princeton.edu/complexity/book.pdf>. This implements the finite-state
disjunction inside a program-block composition. -/
def choices {X : Type*} : (b : Nat) → ((Fin b → Bool) → Form X) → Form X
  | 0,F => F Fin.elim0
  | b+1,F => .either (choices b (fun t => F (Fin.cons false t)))
                     (choices b (fun t => F (Fin.cons true t)))

/-- **Compile a balanced block of transition layers into a formula for each entry.**
A block at height $h$ has $2^h$ layers. Each atomic entry asks whether that transition
sends its source to its target on the current input. Beyond a shorter supplied list,
use identity transitions. At a split the same guessed middle state is used by both halves.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 13 exercises, Exercise 8, p. 253,
<https://theory.cs.princeton.edu/complexity/book.pdf>. This spells out a bounded-width
divide-and-conquer construction for the exercise. -/
def entry {X : Type*} (b : Nat) (L : List (X → (Fin b → Bool) → (Fin b → Bool))) :
    Nat → Nat → (Fin b → Bool) → (Fin b → Bool) → Form X
  | 0,i,p,q => .atom (fun x => decide ((L[i]?.getD (fun _ => id)) x p=q))
  | h+1,i,p,q => choices b (fun z => .both (entry b L h i p z) (entry b L h (i+2^h) z q))

/-- **Balanced table composition simulates the padded program within $(b+1)h$ depth.**
For any list of deterministic layers on $b$-bit labels, a block starting at $i$ with
$2^h$ slots accepts an entry precisely when sequential execution, using identity padding,
ends at its target. The depth is at most $(b+1)h$ over the atomic layer predicates.
Width five fits into three bits by extending its transition tables on the unused codes.
The result is not a synthesis or uniformity theorem for arbitrary atomic predicates.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 13 exercises, Exercise 8, p. 253,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The exercise asks to show that languages
computed by polynomial-size, width-five branching programs are in NC¹. This gives the finite
composition and depth calculation rather than the full class-level assertion. -/
theorem correct {X : Type*} (b h i : Nat) (L : List (X → (Fin b → Bool) → (Fin b → Bool)))
    (x : X) (p q : Fin b → Bool) :
    let go := fun j v => (L[j]?.getD (fun _ => id)) x v
    (eval (entry b L h i p q) x=true ↔
      (List.range (2^h)).foldl (fun v j => go (i+j) v) p=q) ∧
    depth (entry b L h i p q) ≤ (b+1)*h := by
  intro go
  have choice (d : Nat) (F : (Fin d → Bool) → Form X) :
      (eval (choices d F) x=true ↔ ∃ t, eval (F t) x=true) ∧
      ∀ k, (∀ t, depth (F t) ≤ k) → depth (choices d F) ≤ d+k := by
    induction d with
    | zero =>
      constructor
      · constructor
        · intro hx; exact ⟨_,hx⟩
        · rintro ⟨v,hx⟩; change eval (F Fin.elim0) x=true
          rwa [←Subsingleton.elim v Fin.elim0]
      · intro k le; simpa [choices] using le Fin.elim0
    | succ d ih =>
      let G (a : Bool) := fun t : Fin d → Bool => F (Fin.cons a t)
      obtain ⟨z,dz⟩ := ih (G false); obtain ⟨o,do'⟩ := ih (G true)
      constructor
      · simp only [choices,eval,Bool.or_eq_true]; rw [z,o]; constructor
        · rintro (⟨t,h⟩|⟨t,h⟩) <;> exact ⟨_,h⟩
        · rintro ⟨t,h⟩; have eq : Fin.cons (t 0) (Fin.tail t)=t := Fin.cons_self_tail t
          cases e : t 0 with
          | false => exact Or.inl ⟨Fin.tail t,by simpa [G,←e,Fin.cons_self_tail] using h⟩
          | true => exact Or.inr ⟨Fin.tail t,by simpa [G,←e,Fin.cons_self_tail] using h⟩
      · intro k le; have a := dz k (fun t => le _); have c := do' k (fun t => le _)
        change max (depth (choices d (G false))) (depth (choices d (G true)))+1 ≤ _; omega
  induction h generalizing i p q with
  | zero => simp [entry,eval,depth,go]
  | succ h ih =>
    let run (i : Nat) (v : Fin b → Bool) := (List.range (2^h)).foldl (fun v j => go (i+j) v) v
    have split : (List.range (2^(h+1))).foldl (fun v j => go (i+j) v) p=run (i+2^h) (run i p) := by
      rw [pow_succ,Nat.mul_two,List.range_add,List.foldl_append]
      simp [run,Nat.add_assoc,List.foldl_map]
    constructor
    · rw [entry,(choice ..).1,split]; simp only [eval,Bool.and_eq_true]
      change (∃ z, _ ∧ _) ↔ _; simp only [(ih ..).1]; simp [run]
    · apply (choice ..).2 (max ((b+1)*h) ((b+1)*h)+1) _ |>.trans _
      · intro z; exact Nat.succ_le_succ (max_le_max (ih ..).2 (ih ..).2)
      · simp [Nat.mul_succ]; omega

end LayerTables
