/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.BooleanFunctions.Certificate
public import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic

/-! # Which fixed batches replay an adaptive transcript? -/

@[expose] public section
namespace BatchReplay
open Finset StatMech.OSSS

/-- **The truncated trace records both the address asked and the bit returned at each step.**
Termination at a leaf can give fewer entries than the horizon. Repeated reads are recorded.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 11, binary decision trees, pp. 211–212,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The book specifies adaptive paths
through binary decision trees. Defined here. -/
def transcript {I : Type*} (t : DecisionTree I) (x : I → Bool) (d : Nat) : List (I × Bool) :=
  match d,t with
  | 0,_ | _,.leaf _ => []
  | k+1,.node i l r => (i,x i)::transcript (if x i then l else r) x k

/-- **A replay batch determines the entire truncated trace from its own answers.**
Only answers to indices in the given set can be compared, and all inputs are allowed.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 11, binary decision trees, pp. 211–212,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The book gives the model of Boolean
input queries. Defined here. -/
def Replays {I : Type*} (t : DecisionTree I) (d : Nat) (S : Finset I) :=
  ∀ x y : I → Bool,(∀ i ∈ S,x i=y i) → transcript t x d=transcript t y d

/-- **The least replay batch consists exactly of the indices queried on realizable prefixes.**
An index appears in this union precisely when changing that bit alone changes a trace.
Thus the union is itself sufficient and every replay batch contains it. This counts no
address from an unreachable branch, even if that address occurs in the tree. Zero
horizon gives the empty batch, and leaf verdicts need not be distinct.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 11, binary decision trees, pp. 211–212,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The book supplies the decision-tree
setting. Proved here. -/
theorem minimum {I : Type*} [Fintype I] [DecidableEq I] (t : DecisionTree I) (d : Nat) :
    let U := (univ : Finset (I → Bool)).biUnion fun x => ((transcript t x d).map Prod.fst).toFinset
    (∀ S,Replays t d S ↔ U ⊆ S) ∧ IsLeast {S | Replays t d S} U ∧
    ∀ i,i ∈ U ↔ ∃ x,transcript t x d≠transcript t (Function.update x i (!(x i))) d := by
  classical
  intro U
  have path (k) (s : DecisionTree I) (x y : I → Bool)
      (h : ∀ e ∈ (transcript s x k).map Prod.fst,x e=y e) : transcript s x k=transcript s y k := by
    induction k generalizing s with
    | zero => rfl
    | succ k ih => cases s with
      | leaf => rfl
      | node i l r =>
        have hi := h i (by simp [transcript]); simp only [transcript,hi]
        congr 1; apply ih; intro j m; apply h; simpa [transcript,hi] using Or.inr m
  have values (k) (s : DecisionTree I) (x : I → Bool) {i b} (m : (i,b) ∈ transcript s x k) :
      b=x i := by
    induction k generalizing s with
    | zero => simp [transcript] at m
    | succ k ih => cases s with
      | leaf => simp [transcript] at m
      | node j l r => rcases List.mem_cons.mp m with eq|rest
                      · cases eq; rfl
                      · exact ih _ rest
  have member (i : I) : i ∈ U ↔ ∃ x,i ∈ (transcript t x d).map Prod.fst := by simp [U]
  have flip (x : I → Bool) (i) (m : i ∈ (transcript t x d).map Prod.fst) :
      transcript t x d≠transcript t (Function.update x i (!(x i))) d := by
    obtain ⟨⟨j,b⟩,hit,rfl⟩ := List.mem_map.mp m
    intro eq; have o := values _ _ _ hit; rw [eq] at hit
    have z := values _ _ _ hit; simp at z; cases v : x j <;> simp_all
  have iffBatch (S : Finset I) : Replays t d S ↔ U ⊆ S := by
    constructor
    · intro ok i im; obtain ⟨x,m⟩ := (member i).1 im; by_contra no
      apply flip x i m; apply ok; intro j jm; have ne : j≠i := fun eq => no (eq ▸ jm)
      simp [Function.update_of_ne ne]
    · intro sub x y agree; apply path; intro i m; exact agree i (sub ((member i).2 ⟨x,m⟩))
  refine ⟨iffBatch,⟨(iffBatch U).2 Subset.rfl,fun _ h => (iffBatch _).1 h⟩,?_⟩
  intro i; constructor
  · intro im; obtain ⟨x,m⟩ := (member i).1 im; exact ⟨x,flip _ _ m⟩
  · rintro ⟨x,h⟩; by_contra no; apply h; apply path; intro j m
    have ne : j≠i := fun eq => no ((member i).2 ⟨x,eq ▸ m⟩); simp [Function.update_of_ne ne]

end BatchReplay
