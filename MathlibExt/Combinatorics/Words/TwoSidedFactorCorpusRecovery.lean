/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.List.Infix
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-! # Two-sided inversion of an aggregate substring inventory -/

@[expose] public section
namespace FactorCorpus
open Finset

/-- **An occurrence is one split into a left context, the pattern, and a right context.**
The start is uniquely determined by the left context length. For an empty pattern this
includes every gap, including both end gaps of a nonempty text.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, substrings and factors, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture defines
substrings and positions. Defined here. -/
def occurs {A : Type*} [DecidableEq A] (p : List A) : List A → Nat
  | [] => if p=[] then 1 else 0
  | a::s => (if p <+: a::s then 1 else 0)+occurs p s

/-- **The aggregate inventory sums occurrences over the corpus, with document multiplicity.**
Occurrences may overlap. Identical input texts are counted separately.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, substrings and factors, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source
describes contiguous substrings. Defined here. -/
def total {A : Type*} [DecidableEq A] (C : List (List A)) (p : List A) :=
  (C.map (occurs p)).sum

/-- **Two-sided boundary corrections recover every complete word and hence the corpus multiset.**
The exact document count plus the left- and right-extension counts equals the original
occurrence count plus all two-sided extension counts. A document order cannot be recovered,
but no two different document multisets give the same full inventory. The alphabet is
finite and may be empty.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, substrings and factors, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source defines
factors and prefixes of a word. Proved here. -/
theorem recovery {A : Type*} [Fintype A] [DecidableEq A] (C : List (List A)) :
    (∀ p,C.count p+(∑ a : A,total C (a::p))+(∑ b : A,total C (p++[b]))=
      total C p+∑ a : A,∑ b : A,total C (a::(p++[b]))) ∧
    ∀ D : List (List A),(∀ p,total C p=total D p) ↔ C.Perm D := by
  let start (p s : List A) : Nat := if p <+: s then 1 else 0
  have left (p s : List A) : occurs p s=start p s+∑ a : A,occurs (a::p) s := by
    induction s with
    | nil => cases p <;> simp [occurs,start]
    | cons x s ih =>
      have cut (a : A) : occurs (a::p) (x::s)=(if a=x then start p s else 0)+occurs (a::p) s := by
        simp only [occurs,List.cons_prefix_cons]; by_cases h : a=x <;> simp [h,start]
      simp only [cut,sum_add_distrib,sum_ite_eq',mem_univ,ite_true]
      change start p (x::s)+occurs p s=_; omega
  have right (p s : List A) : start p s=(if p=s then 1 else 0)+∑ b : A,start (p++[b]) s := by
    by_cases pref : p <+: s
    · obtain ⟨t,rfl⟩ := pref; cases t with
      | nil =>
        have no (b : A) : ¬(p++[b]) <+: p := by intro h; have q := h.length_le; simp at q
        simp [start,no]
      | cons x t =>
        have each (b : A) : start (p++[b]) (p++x::t)=if b=x then 1 else 0 := by simp [start]
        simp only [each]; simp [start]
    · have none (b : A) : start (p++[b]) s=0 := by
        have no : ¬p++[b] <+: s := fun h => pref ((List.prefix_append p [b]).trans h)
        simp [start,no]
      simp [start,pref,none,show p≠s from fun e => pref (e ▸ List.prefix_refl _)]
  have single (p s : List A) : (if s=p then 1 else 0)+(∑ a : A,occurs (a::p) s)+
      (∑ b : A,occurs (p++[b]) s)=occurs p s+∑ a : A,∑ b : A,occurs (a::(p++[b])) s := by
    have h (b : A) := left (p++[b]) s
    have sum := sum_congr (s₁:=univ) rfl (fun b _ => h b)
    rw [sum_add_distrib,sum_comm (s:=univ) (t:=univ)] at sum
    have a := left p s; have b := right p s
    have e : (if s=p then 1 else 0)=(if p=s then 1 else 0) := by
      by_cases h : s=p
      · subst s; rfl
      · simp [h,Ne.symm h]
    omega
  have inv (L : List (List A)) (p : List A) : L.count p+(∑ a : A,total L (a::p))+
      (∑ b : A,total L (p++[b]))=total L p+∑ a : A,∑ b : A,total L (a::(p++[b])) := by
    induction L with
    | nil => simp [total]
    | cons s L ih =>
      have plus (u) : total (s::L) u=occurs u s+total L u := by simp [total]
      simp only [plus,sum_add_distrib,List.count_cons,beq_iff_eq]; have h := single p s; omega
  refine ⟨inv C,?_⟩; intro D; constructor
  · intro same; apply List.perm_iff_count.mpr; intro p
    have x := inv C p; have y := inv D p; simp only [same] at x; omega
  · intro perm p; exact (perm.map (occurs p)).sum_eq

end FactorCorpus
