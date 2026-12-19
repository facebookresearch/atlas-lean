/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.List.Sublists
import Mathlib.Tactic

/-! # Optimal palindrome partitions constrained at a cut -/

@[expose] public section
namespace PalCuts
open Finset

/-- **A valid partition consists of nonempty palindromes whose concatenation is the input.**
The empty list is a valid partition of the empty word. Equal pieces at different positions
are allowed, but cut positions always increase strictly.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
Exercise 24, pp. 14–15; Lecture 5, palindrome examples, pp. 6–8,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text defines
palindromes. Defined here. -/
def Valid {A : Type*} (w : List A) (p : List (List A)) :=
  p.flatten=w ∧ ∀ u ∈ p,u≠[] ∧ u.reverse=u

/-- **List all segmentations into nonempty consecutive pieces, regardless of palindromicity.**
The positions, not a dictionary of possible words, determine these choices.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
Exercise 24, pp. 14–15; Lecture 5, palindrome examples, pp. 6–8,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text defines
palindromes. Defined here. -/
def raw {A : Type*} [DecidableEq A] : List A → Finset (List (List A))
  | [] => {[]}
  | a::w => ((raw w).image ([a]::·)) ∪ ((raw w).image (fun p => match p with
      | [] => [[a]] | u::ps => (a::u)::ps))

/-- **The score is the minimum number of pieces in a palindromic segmentation.**
There is always at least one such segmentation, even on the empty word. The default bound
for an empty candidate family is one more than the word length.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
Exercise 24, pp. 14–15; Lecture 5, palindrome examples, pp. 6–8,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text defines
palindromes. Defined here. -/
def score {A : Type*} [DecidableEq A] (w : List A) :=
  let S := (raw w).filter (fun p => p.all (fun u => u.reverse==u))
  if h : S.Nonempty then S.inf' h List.length else w.length+1

/-- **The optimal set contains each minimum-piece palindrome partition once.**
Its cardinality counts positional factorizations, not just possible lists of piece lengths
without reference to the input word.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
Exercise 24, pp. 14–15; Lecture 5, palindrome examples, pp. 6–8,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text defines
palindromes. Defined here. -/
def opts {A : Type*} [DecidableEq A] (w : List A) :=
  (raw w).filter (fun p => p.all (fun u => u.reverse==u) && p.length==score w)

/-- **The number of optimal partitions through a given boundary is either zero or a product.**
For two adjacent words, the cut between them can occur in an optimal partition exactly
when the sum of the separate minimum piece counts is globally minimal. In that case
its multiplicity is the product of the two optimal-set sizes. Thus a mandatory cut has
through-count equal to the full optimal-set size. Cuts at either end are included.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
Exercise 24, pp. 14–15; Lecture 5, palindrome examples, pp. 6–8,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text defines
palindromes. Proved here. -/
theorem boundary {A : Type*} [DecidableEq A] (x y : List A) :
    let joins := ((opts x) ×ˢ (opts y)).image (fun (p,q) => p++q)
    let through := (opts (x++y)).filter (fun s => decide (∃ i≤s.length,(s.take i).flatten=x))
    through=(if score x+score y=score (x++y) then joins else ∅) ∧
      joins.card=(opts x).card*(opts y).card := by
  classical
  have rawOk (w : List A) (p : List (List A)) : p ∈ raw w ↔ p.flatten=w ∧ ∀ u ∈ p,u≠[] := by
    induction w generalizing p with
    | nil => cases p with | nil => simp [raw] | cons u p => cases u <;> simp [raw]
    | cons a w ih =>
      constructor
      · intro h; simp only [raw,mem_union,mem_image] at h
        rcases h with ⟨q,h,rfl⟩|⟨q,h,rfl⟩ <;> obtain ⟨f,ne⟩ := (ih q).1 h
        · simpa [f] using ne
        · cases q <;> simp_all
      · rintro ⟨f,ne⟩; cases p with
        | nil => simp at f
        | cons u p => cases u with
          | nil => exact (ne [] (by simp) rfl).elim
          | cons b u =>
            simp only [List.flatten_cons,List.cons_append,List.cons.injEq] at f
            obtain ⟨rfl,f⟩ := f; cases u with
            | nil => exact mem_union_left _ (mem_image.mpr ⟨p,(ih _).2 ⟨f,by grind⟩,rfl⟩)
            | cons c u => exact mem_union_right _ (mem_image.mpr ⟨(c::u)::p,
                (ih _).2 ⟨f,by simp; grind⟩,rfl⟩)
  let allP (w : List A) := (raw w).filter (fun p => p.all (fun u => u.reverse==u))
  have memAll (w) (p : List (List A)) : p ∈ allP w ↔ Valid w p := by
    simp [allP,rawOk,Valid]; grind
  have non (w : List A) : (allP w).Nonempty := by
    refine ⟨w.map (fun a => [a]),(memAll w _).2 ?_⟩
    constructor
    · induction w <;> simp_all
    · intro u hu; obtain ⟨a,_,rfl⟩ := List.mem_map.mp hu; simp
  have sc (w : List A) : score w=(allP w).inf' (non w) List.length := by
    unfold score; exact dite_eq_left (non w)
  have opt (w : List A) (p : List (List A)) : p ∈ opts w ↔ Valid w p ∧ p.length=score w := by
    simp [opts,rawOk,Valid]; grind
  have lower (w : List A) (p : List (List A)) (h : Valid w p) : score w≤p.length :=
    sc w ▸ inf'_le _ ((memAll ..).2 h)
  have combine (p q) (a : Valid x p) (b : Valid y q) : Valid (x++y) (p++q) := by
    simp_all [Valid]; grind
  have best (w : List A) : (opts w).Nonempty := by
    obtain ⟨p,m,e⟩ := exists_mem_eq_inf' (s:=allP w) (non w) List.length
    exact ⟨p,(opt ..).2 ⟨(memAll ..).1 m,(sc w |>.trans e).symm⟩⟩
  intro joins through
  have global : score (x++y)≤score x+score y := by
    obtain ⟨p,hp⟩ := best x; obtain ⟨q,hq⟩ := best y
    have l := (opt ..).1 hp; have r := (opt ..).1 hq; have := lower _ _ (combine _ _ l.1 r.1)
    simpa [l.2,r.2] using this
  constructor
  · have factor (s : List (List A)) (hs : Valid (x++y) s) (i : Nat) (cut : (s.take i).flatten=x) :
        Valid x (s.take i) ∧ Valid y (s.drop i) := by
      have eq := congrArg List.flatten (List.take_append_drop i s)
      rw [List.flatten_append,cut,hs.1] at eq
      exact ⟨⟨cut,fun u h => hs.2 u (List.mem_of_mem_take h)⟩,
        ⟨List.append_cancel_left eq,fun u h => hs.2 u (List.mem_of_mem_drop h)⟩⟩
    ext s; constructor
    · intro hit; obtain ⟨os,split⟩ := mem_filter.mp hit
      obtain ⟨i,_,cut⟩ := of_decide_eq_true split
      have hs := (opt ..).1 os; have ⟨l,r⟩ := factor s hs.1 i cut
      have le := lower _ _ l; have re := lower _ _ r
      have lengths := congrArg List.length (List.take_append_drop i s)
      rw [List.length_append,hs.2] at lengths
      have budget : score x+score y=score (x++y) := by omega
      rw [ite_eq_left budget]; apply mem_image.mpr
      exact ⟨(s.take i,s.drop i),mem_product.mpr ⟨(opt x (s.take i)).2 ⟨l,by omega⟩,
          (opt y (s.drop i)).2 ⟨r,by omega⟩⟩,
        List.take_append_drop ..⟩
    · intro hit; split at hit
      next budget =>
        obtain ⟨⟨p,q⟩,m,rfl⟩ := mem_image.mp hit; obtain ⟨l,r⟩ := mem_product.mp m
        have hp := (opt ..).1 l; have hq := (opt ..).1 r
        exact mem_filter.mpr ⟨(opt ..).2 ⟨combine _ _ hp.1 hq.1,by simp [hp.2,hq.2,budget]⟩,
          decide_eq_true ⟨p.length,by simp,by simp [hp.1.1]⟩⟩
      next => simp at hit
  · change ((opts x ×ˢ opts y).image _).card=_
    rw [Finset.card_image_of_injOn,Finset.card_product]; intro p hp q hq eq
    have l := ((opt ..).1 (mem_product.mp hp).1).2
    have r := ((opt ..).1 (mem_product.mp hq).1).2
    exact Prod.ext (List.append_inj_left eq (l.trans r.symm))
      (List.append_inj_right eq (l.trans r.symm))

/-- **A boundary is mandatory exactly when the optimal product count exhausts all optima.**
The cut count includes every least-piece palindrome segmentation using that boundary
once. A cut incompatible with the optimal piece budget contributes zero, rather than
the product of two positive counts.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
Exercise 24, pp. 14–15; Lecture 5, palindrome examples, pp. 6–8,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text defines
palindromes. Proved here. -/
theorem mandatory {A : Type*} [DecidableEq A] (x y : List A) :
    let ways := if score x+score y=score (x++y) then (opts x).card*(opts y).card else 0
    (((opts (x++y)).filter (fun s => decide (∃ i≤s.length,(s.take i).flatten=x))).card=ways) ∧
      ((∀ s ∈ opts (x++y),∃ i≤s.length,(s.take i).flatten=x) ↔ ways=(opts (x++y)).card) := by
  intro ways; have ⟨eq,cnt⟩ := boundary x y
  let P (s : List (List A)) := decide (∃ i≤s.length,(s.take i).flatten=x)
  have num : ((opts (x++y)).filter (fun s => P s)).card=ways := by
    have h := congrArg Finset.card eq; by_cases b : score x+score y=score (x++y)
    · simpa [P,ways,b,cnt] using h
    · simpa [P,ways,b] using h
  refine ⟨num,?_⟩; rw [←num,Finset.card_filter_eq_iff]; simp [P]

end PalCuts
