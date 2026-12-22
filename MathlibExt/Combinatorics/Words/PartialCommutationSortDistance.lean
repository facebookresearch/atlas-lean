/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.List.Chain
import Mathlib.Tactic

/-! # Shortest paths to sorted order by independent neighboring exchanges -/

@[expose] public section
namespace TraceSort

/-- **An inversion charges a pair of occurrences in strictly descending priority order.**

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, word indices and subsequences, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source supplies
indexed words. The strict inversion charge is local. Defined here. -/
def bill {A : Type*} (r : A → Nat) : List A → Nat
  | [] => 0 | a::w => w.countP (fun b => decide (r b<r a))+bill r w

/-- **A sorting schedule may exchange only independent adjacent occurrences.**
The budget bounds the number of exchanges; no operation is needed on a sorted word.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, word indices and subsequences, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source gives
word positions. The permission-constrained schedule is local. Defined here. -/
inductive Within {A : Type*} (r : A → Nat) (free : A → A → Prop) : Nat → List A → Prop
  | stop {w k} : w.Pairwise (fun a b => r a ≤ r b) → Within r free k w
  | swap {a b l v k} : free a b → Within r free k (l++b::a::v) → Within r free (k+1) (l++a::b::v)

/-- **Every inverted pair must be independent, and the inversion bill is the exact budget.**
If a word is not sorted, it has two consecutive occurrences in the wrong order.
When the permission condition holds this exchange removes exactly one inversion and
keeps the condition true. Conversely even a schedule containing detours cannot repair
more than one inversion per exchange or reverse the order of a forbidden pair.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, word indices and subsequences, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source supplies
indexed words. The restricted sorting criterion is local. Proved here. -/
theorem distance {A : Type*} (r : A → Nat) (free : A → A → Prop)
    (sym : ∀ {a b}, free a b → free b a)
    (w : List A) (k : Nat) : Within r free k w ↔
      w.Pairwise (fun a b => r a ≤ r b ∨ free a b) ∧ bill r w ≤ k := by
  let ok := fun w : List A => w.Pairwise (fun a b => r a ≤ r b ∨ free a b)
  have stable (l v : List A) (a b) (f : free a b) : ok (l++a::b::v) ↔ ok (l++b::a::v) := by
    simp only [ok,List.pairwise_append,List.pairwise_cons,List.mem_cons,forall_eq_or_imp]
    have := sym f; grind
  have swapbill (l v : List A) (a b) :
      bill r (l++a::b::v)+(if r a<r b then 1 else 0)=
        bill r (l++b::a::v)+(if r b<r a then 1 else 0) := by
    induction l with
    | nil => simp [bill,List.countP_cons]; omega
    | cons c l ih =>
      simp only [List.cons_append,bill,List.countP_append,List.countP_cons] at *; omega
  have sorted {v : List A} (s : v.Pairwise (fun a b => r a≤r b)) : bill r v=0 := by
    induction v with
    | nil => rfl
    | cons a v ih => obtain ⟨le,tail⟩ := List.pairwise_cons.mp s
                     simp only [bill,ih tail,Nat.add_zero]; apply List.countP_eq_zero.mpr
                     intro b m; simpa using le b m
  have bad (v : List A) (h : ¬v.Pairwise (fun a b => r a ≤ r b)) :
      ∃ l a b t,v=l++a::b::t ∧ r b<r a := by
    induction v with
    | nil => simp at h
    | cons a v ih =>
      by_cases s : v.Pairwise (fun a b => r a≤r b)
      · cases v with
        | nil => simp at h
        | cons b v => refine ⟨[],a,b,v,rfl,?_⟩; by_contra! le
                      apply h; apply List.pairwise_cons.mpr; refine ⟨?_,s⟩
                      intro c m; rcases List.mem_cons.mp m with rfl|m
                      · exact le
                      · exact le.trans ((List.pairwise_cons.mp s).1 c m)
      · obtain ⟨l,b,c,t,e,lt⟩ := ih s; exact ⟨a::l,b,c,t,by rw [e]; rfl,lt⟩
  constructor
  · intro path; induction path with
    | stop s => exact ⟨s.imp (fun h => Or.inl h),by rw [sorted s]; omega⟩
    | @swap a b l v k f _ ih =>
      have eq := swapbill l v a b
      exact ⟨(stable _ _ _ _ f).2 ih.1,by have := ih.2; split_ifs at eq <;> omega⟩
  · rintro ⟨o,bound⟩; induction k generalizing w with
    | zero => by_contra no; have ns : ¬w.Pairwise (fun a b => r a≤r b) := fun s => no (.stop s)
              obtain ⟨l,a,b,t,rfl,lt⟩ := bad _ ns; have e := swapbill l t a b
              simp [lt,lt.asymm] at e; omega
    | succ k ih => by_cases s : w.Pairwise (fun a b => r a ≤ r b)
                   · exact .stop s
                   · obtain ⟨l,a,b,t,rfl,lt⟩ := bad _ s
                     have p := (List.pairwise_append.mp o).2.1
                     have f := ((List.pairwise_cons.mp p).1 b (by simp)).resolve_left lt.not_ge
                     have e := swapbill l t a b; simp [lt,lt.asymm] at e
                     exact .swap f (ih _ ((stable l t a b f).1 o) (by omega))

end TraceSort
