/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.List.Sublists
public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-! # Common subsequence multiplicities for pairs of position selections -/

@[expose] public section
namespace PairedPicks

/-- **All selections of positions are listed by the word spelled at those positions.**
Different position choices with the same spelling are separate entries. The empty word
has the single empty selection.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, pp. 6–7, <https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The
text defines subsequences by deletion. Defined here. -/
def picks {A : Type*} : List A → List (List A)
  | [] => [[]] | a::s => picks s ++ (picks s).map (a::·)

/-- **The embeddings of a prescribed word count the positional selections spelling it.**
The target word is fixed; this count is not a membership indicator.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, pp. 6–7, <https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The
text describes subsequences. Defined here. -/
def embeddings {A : Type*} [DecidableEq A] (s w : List A) := (picks s).count w

/-- **The size-$k$ alignment census counts pairs of equal-spelling positional selections.**
Select positions independently in the two supplied words. Only matching spellings of the
prescribed length contribute. Matching words with several embeddings contribute every pair.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, pp. 6–7, <https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The
text defines ordered subsequences. Defined here. -/
def census {A : Type*} [DecidableEq A] (s t : List A) (k : Nat) :=
  (((picks s).filter (fun w => w.length=k)).map (embeddings t)).sum

/-- **Extending both words gives an inclusion-exclusion law for alignment counts at each size.**
For positive size, dropping either first letter counts the selections that omit at least
one of them, with those omitting both counted twice. Using both is possible only for
equal letters and contributes the previous size on the two tails. At size zero the
empty pair is unique. Grouping by spellings gives a sum of products of the two separate
embedding counts, not merely a count of distinct common words.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, pp. 6–7, <https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The
source defines subsequence selection. Proved here. -/
theorem relation {A : Type*} [DecidableEq A] (s t : List A) (a b : A) (k : Nat) :
    census s t 0=1 ∧ census s t k=(∑ w ∈ ((picks s).filter (fun w => w.length=k)).toFinset,
      embeddings s w*embeddings t w) ∧
    census (a::s) (b::t) (k+1)+census s t (k+1)=
      census (a::s) t (k+1)+census s (b::t) (k+1)+(if a=b then census s t k else 0) := by
  have empty (x : List A) : (picks x).count []=1 := by
    induction x with | nil => rfl | cons c x ih => simp [picks,ih,List.count_eq_zero]
  have zero (x : List A) : ((picks x).filter (fun w => w.length=0))=[[]] := by
    induction x with
    | nil => rfl
    | cons c x ih =>
      simpa [picks,List.filter_append,List.filter_map,Function.comp_def] using ih
  have hit (c : A) (x y : List A) (d : A) : embeddings (c::x) (d::y)=
      embeddings x (d::y)+(if c=d then embeddings x y else 0) := by
    by_cases h : c=d
    · subst d; simp [embeddings,picks,List.count_map_of_injective,List.cons_injective]
    · have ne : (d::y) ∉ (picks x).map (c::·) := by simp [h]
      simp [embeddings,picks,h,List.count_eq_zero.mpr ne]
  let sum (x : List (List A)) (f : List A → Nat) := (x.map f).sum
  have group (xs : List (List A)) (f : List A → Nat) :
      sum xs f=∑ w ∈ xs.toFinset,xs.count w*f w := by
    simpa only [sum,List.count_eq_countP,beq_eq_decide,smul_eq_mul]
      using Finset.sum_list_map_count xs f
  refine ⟨by simp only [census,zero,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    Nat.add_zero,embeddings,empty],?_,?_⟩
  · change sum _ _=_; rw [group]; apply Finset.sum_congr rfl; intro w m
    have len : w.length=k := by simpa using (List.mem_filter.mp (List.mem_toFinset.mp m)).2
    rw [List.count_filter (by simp [len])]; rfl
  · have peel (c : A) (x y : List A) : census (c::x) y (k+1)=census x y (k+1)+
        sum ((picks x).filter (fun w => w.length=k)) (fun w => embeddings y (c::w)) := by
      simp [census,picks,List.filter_append,List.filter_map,List.map_map,Function.comp_def,sum]
    rw [peel,peel]; by_cases eq : a=b
    · subst b; have add (xs : List (List A)) : sum xs (fun w => embeddings (a::t) (a::w))=
          sum xs (fun w => embeddings t (a::w))+sum xs (embeddings t) := by
        induction xs with
        | nil => rfl
        | cons x xs ih =>
          simp only [sum,List.map_cons,List.sum_cons,hit,ite_true] at ih ⊢; omega
      rw [add]; simp only [ite_true]; change _=_+_+sum _ _; omega
    · have same (xs : List (List A)) : sum xs (fun w => embeddings (b::t) (a::w))=
          sum xs (fun w => embeddings t (a::w)) := by simp [sum,hit,Ne.symm eq]
      rw [same]; simp [eq]; omega

end PairedPicks
