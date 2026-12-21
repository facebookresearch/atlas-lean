/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Card
import Mathlib.Tactic

/-! # Recovering the label in a noiseless full Boolean evaluation code -/

@[expose] public section
namespace LabelQueries

/-- **A query reads an arbitrary Boolean predicate evaluated at the hidden label.**
This is a coordinate of the full long-code table of the label. Subsequent predicates may
depend on the earlier responses. A leaf gives one proposed label, possibly mistaken.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §19.3.3, Definition 19.10, p. 391; Chapter 11, decision-tree model, p. 211,
<https://theory.cs.princeton.edu/complexity/book.pdf>. This is a binary decision tree with
access to the full evaluation encoding. -/
inductive Tree (X : Type*) where | guess (x : X) | read (q : X → Bool) (no yes : Tree X)

/-- **Decode by following answers from the noiseless table to a proposed label.**
An internal predicate is evaluated on the unknown label; false chooses the first subtree
and true the second. The decoder never receives an index other than through its answers.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §19.3.3, Definition 19.10, p. 391; Chapter 11, decision-tree model, p. 211,
<https://theory.cs.princeton.edu/complexity/book.pdf>. This specifies deterministic read
access to the coordinate table. -/
def output {X : Type*} : Tree X → X → X
  | .guess z,_ => z | .read q l r,x => if q x then output r x else output l x

/-- **Measure the largest possible number of predicates on a root-to-leaf path.**
A tree that guesses immediately has depth zero even if the label type has many values.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §19.3.3, Definition 19.10, p. 391; Chapter 11, decision-tree model, p. 211,
<https://theory.cs.princeton.edu/complexity/book.pdf>. This is the worst-path cost in the
lecture's decision-tree model. -/
def depth {X : Type*} : Tree X → Nat
  | .guess _ => 0 | .read _ l r => max (depth l) (depth r)+1

/-- **Choose all coordinate predicates of a bit-vector label in a fixed order.**
Accumulated answers, kept in reverse order, initialize the leaf once every bit has been
read. Coordinates are given as a finite list so this construction is also valid if the
list repeats a predicate. The leaves store lists, interpreted as guesses for bit strings.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §19.3.3, Definition 19.10, p. 391; Chapter 11, decision-tree model, p. 211,
<https://theory.cs.princeton.edu/complexity/book.pdf>. This is the explicit upper-bound
questionnaire for a binary label. -/
def extract (qs : List Nat) (seen : List Bool) : Tree (List Bool) :=
  match qs with
  | [] => .guess seen.reverse
  | i::is => .read (fun w => w[i]?.getD false) (extract is (false::seen)) (extract is (true::seen))

/-- **A depth-$d$ tree identifies at most $2^d$ labels of a finite set; reading the $k$
coordinates in order identifies every $k$-bit list at depth $k$.** From any finite set of
candidates, a depth-$d$ tree identifies at most $2^d$ labels correctly, since each correct one
occurs at a distinct leaf. The fixed coordinate queries recover every word of length $k$ at
depth $k$, including the empty label at zero. The bound allows adaptive queries; it does not
concern testing a possibly corrupt code.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §19.3.3, Definition 19.10, p. 391; Chapter 11, decision-tree model, p. 211,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The book defines the long code. The
counting bound uses the leaf-counting argument of the book's decision-tree lower bounds
(Chapter 11, p. 211; proof of Lemma 14.16, p. 261). -/
theorem identification {X : Type*} [DecidableEq X] (t : Tree X) (S : Finset X) (k : Nat) :
    (S.filter (fun x => output t x=x)).card ≤ 2^(depth t) ∧
    depth (extract (List.range k) [])=k ∧ ∀ w : List Bool, w.length=k →
      output (extract (List.range k) []) w=w := by
  have lower (u : Tree X) (s : Finset X) : (s.filter (fun x => output u x=x)).card ≤ 2^depth u := by
    induction u generalizing s with
    | guess z =>
      have sub : s.filter (fun x => output (.guess z) x=x) ⊆ {z} :=
        fun x hx => Finset.mem_singleton.mpr (Finset.mem_filter.mp hx).2.symm
      exact (Finset.card_le_card sub).trans (by simp [depth])
    | read q l r il ir =>
      have sub : s.filter (fun x => output (.read q l r) x=x) ⊆
          s.filter (fun x => output l x=x) ∪ s.filter (fun x => output r x=x) := by
        intro x m; obtain ⟨hs,h⟩ := Finset.mem_filter.mp m; cases e : q x <;> simp_all [output]
      have a := (Finset.card_le_card sub).trans (Finset.card_union_le ..)
      have b := il s; have c := ir s
      have dl : (2:Nat)^depth l ≤ 2^max (depth l) (depth r) :=
        Nat.pow_le_pow_right (by decide) (le_max_left ..)
      have dr : (2:Nat)^depth r ≤ 2^max (depth l) (depth r) :=
        Nat.pow_le_pow_right (by decide) (le_max_right ..)
      simp only [depth,pow_succ]; omega
  have run (is : List Nat) (seen w : List Bool) : depth (extract is seen)=is.length ∧
      output (extract is seen) w=seen.reverse++is.map (fun i => w[i]?.getD false) := by
    induction is generalizing seen with
    | nil => simp [extract,output,depth]
    | cons i is ih =>
      cases e : w[i]?.getD false <;> simp [extract,output,depth,ih,e,List.append_assoc]
  refine ⟨lower ..,by simpa using (run (List.range k) [] []).1,?_⟩
  intro w h; rw [(run ..).2]; subst k; simp only [List.reverse_nil,List.nil_append]
  apply List.ext_getElem <;> simp_all

end LabelQueries
