/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic

/-! # Protocol synthesis by subrectangle tests -/

@[expose] public section
namespace TableProtocol

/-- **A binary deterministic communication protocol with local membership tests.**
At a row node only the row holder speaks, sending whether its input is in the named set.
Column nodes work symmetrically. Each leaf announces a public bit. The two subtrees may
use different speakers and different local questions.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 12 exercises, Exercise 12, p. 232 and §12.2.2, pp. 223–224,
<https://theory.cs.princeton.edu/complexity/book.pdf>. This is a finite representation of the
row and column splits discussed in the text. -/
inductive Tree (I J : Type*) where
  | out (b : Bool) | row (s : Finset I) (yes no : Tree I J)
  | col (t : Finset J) (yes no : Tree I J)

/-- **Compute the verdict on one input pair.**
Follow only the branch selected by each speaker on this pair of inputs.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 12 exercises, Exercise 12, p. 232 and §12.2.2, pp. 223–224,
<https://theory.cs.princeton.edu/complexity/book.pdf>. This is the bounded-depth protocol
semantics used in the search. -/
def run {I J : Type*} [DecidableEq I] [DecidableEq J] (i : I) (j : J) : Tree I J → Bool
  | .out b => b
  | .row s a b => if i ∈ s then run i j a else run i j b
  | .col t a b => if j ∈ t then run i j a else run i j b

/-- **Maximum number of binary messages along any path.**
A leaf costs zero. Each local split consumes a bit, followed by the deeper remaining cost.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 12 exercises, Exercise 12, p. 232 and §12.2.2, pp. 223–224,
<https://theory.cs.princeton.edu/complexity/book.pdf>. This is the worst-branch size
constraint imposed on the syntactic search. -/
def depth {I J : Type*} : Tree I J → Nat
  | .out _ => 0
  | .row _ a b | .col _ a b => max (depth a) (depth b)+1

private def mono {I J : Type*} (f : I → J → Bool) (s : Finset I) (t : Finset J) :=
  decide (∃ b : Bool, ∀ i ∈ s, ∀ j ∈ t, f i j=b)

/-- **Test constant rectangles and all local splits up to a given depth.**
At positive depth the checker may stop immediately, or divide either coordinate set into
an arbitrary subset and its complement within the current rectangle. Both pieces must
pass the smaller budget. This definition uses no list of candidate protocol trees.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 12 exercises, Exercise 12, p. 232 and §12.2.2, pp. 223–224,
<https://theory.cs.princeton.edu/complexity/book.pdf>. This is a bounded search for the
exercise's explicit-table decision problem. -/
@[no_expose] def check {I J : Type*} [DecidableEq I] [DecidableEq J] (f : I → J → Bool) :
    Nat → Finset I → Finset J → Bool
  | 0,s,t => mono f s t
  | k+1,s,t => mono f s t || decide (∃ u ∈ s.powerset, check f k u t ∧ check f k (s\u) t) ||
      decide (∃ v ∈ t.powerset, check f k s v ∧ check f k s (t\v))

private def correct {I J : Type*} [DecidableEq I] [DecidableEq J] (f : I → J → Bool)
    (s : Finset I) (t : Finset J) (p : Tree I J) := ∀ i ∈ s, ∀ j ∈ t, run i j p = f i j

/-- **The finite search succeeds exactly when a protocol within budget fits the table.**
Correctness is relative to the supplied rows and columns. Thus an empty rectangle can use
a constant leaf even if the other dimension is nonempty. For the full finite table the
criterion decides protocol existence; it makes no claim about a uniform time bound or an
optimal implementation of the powerset search.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 12 exercises, Exercise 12, p. 232 and §12.2.2, pp. 223–224,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The exercise asks for a complexity
upper bound. This proves the semantic decision criterion rather than a Turing-machine
complexity theorem. -/
theorem synthesis {I J : Type*} [DecidableEq I] [DecidableEq J] (f : I → J → Bool)
    (k : Nat) (s : Finset I) (t : Finset J) : check f k s t = true ↔
    ∃ p : Tree I J, depth p ≤ k ∧ ∀ i ∈ s, ∀ j ∈ t, run i j p=f i j := by
  change _ ↔ ∃ p, depth p ≤ k ∧ correct f s t p
  have leaf {s : Finset I} {t : Finset J} (b : Bool) : correct f s t (.out b) ↔
      ∀ i ∈ s, ∀ j ∈ t, f i j=b := by
    constructor <;> intro h i hi j hj <;> exact (h i hi j hj).symm
  induction k generalizing s t with
  | zero =>
    simp only [check,mono,decide_eq_true_eq]; constructor
    · rintro ⟨b,h⟩; exact ⟨.out b,le_rfl,(leaf b).2 h⟩
    · rintro ⟨p,h,g⟩; cases p with
      | out b => exact ⟨b,(leaf b).1 g⟩
      | row | col => simp [depth] at h
  | succ k ih =>
    simp only [check,mono,Bool.or_eq_true,decide_eq_true_eq,Finset.mem_powerset,ih]
    constructor
    · rintro ((⟨b,h⟩|⟨u,_,⟨a,ha,ca⟩,b,hb,cb⟩)|⟨v,_,⟨a,ha,ca⟩,b,hb,cb⟩)
      · exact ⟨.out b,Nat.zero_le _,(leaf b).2 h⟩
      · refine ⟨.row u a b,Nat.succ_le_succ (max_le ha hb),?_⟩; intro i hi j hj
        by_cases m : i ∈ u
        · simpa [run,m] using ca i m j hj
        · simpa [run,m] using cb i (Finset.mem_sdiff.mpr ⟨hi,m⟩) j hj
      · refine ⟨.col v a b,Nat.succ_le_succ (max_le ha hb),?_⟩; intro i hi j hj
        by_cases m : j ∈ v
        · simpa [run,m] using ca i hi j m
        · simpa [run,m] using cb i hi j (Finset.mem_sdiff.mpr ⟨hj,m⟩)
    · rintro ⟨p,h,g⟩; cases p with
      | out b => exact Or.inl (Or.inl ⟨b,(leaf b).1 g⟩)
      | row u a b =>
        obtain ⟨ha,hb⟩ := max_le_iff.mp (Nat.le_of_succ_le_succ h)
        refine Or.inl (Or.inr ⟨s∩u,Finset.inter_subset_left,⟨a,ha,?_⟩,b,hb,?_⟩)
        · intro i hi j hj; obtain ⟨l,m⟩ := Finset.mem_inter.mp hi; simpa [run,m] using g i l j hj
        · intro i hi j hj; obtain ⟨l,m⟩ := Finset.mem_sdiff.mp hi
          have e : i ∉ u := fun h => m (Finset.mem_inter.mpr ⟨l,h⟩); simpa [run,e] using g i l j hj
      | col v a b =>
        obtain ⟨ha,hb⟩ := max_le_iff.mp (Nat.le_of_succ_le_succ h)
        refine Or.inr ⟨t∩v,Finset.inter_subset_left,⟨a,ha,?_⟩,b,hb,?_⟩
        · intro i hi j hj; obtain ⟨l,m⟩ := Finset.mem_inter.mp hj; simpa [run,m] using g i hi j l
        · intro i hi j hj; obtain ⟨l,m⟩ := Finset.mem_sdiff.mp hj
          have e : j ∉ v := fun h => m (Finset.mem_inter.mpr ⟨l,h⟩); simpa [run,e] using g i hi j l

end TableProtocol
