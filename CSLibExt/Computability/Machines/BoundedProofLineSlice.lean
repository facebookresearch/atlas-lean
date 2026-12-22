/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.List.Basic
import Mathlib.Tactic

/-! # Backward slicing of bounded proof certificates -/

@[expose] public section
namespace ProofSlice

/-- **Check a proof whose lines are stored newest first.**
A line records its conclusion and the finite set of premises it needs. A fixed rule
predicate checks the local inference. Every premise must be an initial fact or occur
in an older line; citing one's own line or a later line does not suffice.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §2.7.2, NP and mathematical proofs, p. 58,
<https://theory.cs.princeton.edu/complexity/book.pdf>. This specifies finite local proof
checking with explicit dependencies by fact. -/
def Valid {F : Type*} [DecidableEq F] (rule : F → Finset F → Prop) (base : Finset F) :
    List (F × Finset F) → Prop
  | [] => True
  | (f,p)::xs => rule f p ∧ p ⊆ base ∪ (xs.map Prod.fst).toFinset ∧ Valid rule base xs

/-- **Keep a line only if its conclusion is still needed.**
When keeping a line, replace that obligation by all of its premises and continue through
the older lines. Return both the retained subsequence and obligations still open at the
beginning. The scan keeps the first line it meets (the newest) that concludes a current
obligation; that line's premises can make the same fact an obligation again, so several lines
with the same conclusion may be kept.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §2.7.2, NP and mathematical proofs, p. 58,
<https://theory.cs.princeton.edu/complexity/book.pdf>. This is a backward pruning pass on the
bounded explicit certificates. -/
def trim {F : Type*} [DecidableEq F] : List (F × Finset F) → Finset F →
    List (F × Finset F) × Finset F
  | [],need => ([],need)
  | (f,p)::xs,need => if f ∈ need then
      let (ys,rest) := trim xs (need.erase f ∪ p); ((f,p)::ys,rest)
    else trim xs need

/-- **A valid proof may be sliced without increasing its line budget.**
Assume each requested conclusion is initially known or occurs in the proof. Then the
retained subsequence is valid, contains all requested facts not known initially, and
leaves only initially known facts unresolved. Its line count is at most the original
count. This is not a claim that the slice is shortest among all proofs of the targets.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §2.7.2, NP and mathematical proofs, p. 58,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source motivates proofs checked one
inference at a time with a length bound. The slicing invariant here uses only earlier facts,
not properties of a specific logic. -/
theorem sound {F : Type*} [DecidableEq F] (rule : F → Finset F → Prop) (base need : Finset F)
    (xs : List (F × Finset F)) (ok : Valid rule base xs)
    (supplied : need ⊆ base ∪ (xs.map Prod.fst).toFinset) :
    let (ys,rest) := trim xs need
    ys.Sublist xs ∧ ys.length ≤ xs.length ∧ Valid rule base ys ∧
    need ⊆ base ∪ (ys.map Prod.fst).toFinset ∧ rest ⊆ base := by
  induction xs generalizing need with
  | nil => simpa [trim,Valid] using supplied
  | cons line xs ih =>
    obtain ⟨f,p⟩ := line; obtain ⟨localRule,deps,old⟩ := ok
    have tail {a : F} (m : a ∈ need) (ne : a ≠ f) : a ∈ base ∪ (xs.map Prod.fst).toFinset := by
      have h := supplied m; simpa [ne] using h
    by_cases e : f ∈ need
    · let more := need.erase f ∪ p
      have haveMore : more ⊆ base ∪ (xs.map Prod.fst).toFinset := by
        intro a ma; rcases Finset.mem_union.mp ma with er|dep
        · exact tail (Finset.mem_erase.mp er).2 (Finset.mem_erase.mp er).1
        · exact deps dep
      generalize h : trim xs more = pair
      obtain ⟨ys,rest⟩ := pair
      have v := ih more old haveMore; rw [h] at v
      obtain ⟨sub,le,valid,cover,done⟩ := v
      simp only [trim,e,↓reduceIte]; rw [show trim xs (need.erase f ∪ p)=(ys,rest) from h]
      refine ⟨sub.cons_cons _,by simpa using le,
        ⟨localRule,fun a m => cover (Finset.mem_union_right _ m),valid⟩,?_,done⟩
      intro a ma; by_cases eq : a=f
      · simp [eq]
      · have z := cover (Finset.mem_union_left p (Finset.mem_erase.mpr ⟨eq,ma⟩)); simpa [eq] using z
    · have allOld : need ⊆ base ∪ (xs.map Prod.fst).toFinset := fun a ma =>
        tail ma (fun eq => e (eq ▸ ma))
      generalize h : trim xs need = pair
      obtain ⟨ys,rest⟩ := pair
      have v := ih need old allOld; rw [h] at v
      obtain ⟨sub,le,v,c,d⟩ := v; simp only [trim,e,↓reduceIte,h]
      exact ⟨sub.cons _,by simpa using Nat.le_succ_of_le le,v,c,d⟩

end ProofSlice
