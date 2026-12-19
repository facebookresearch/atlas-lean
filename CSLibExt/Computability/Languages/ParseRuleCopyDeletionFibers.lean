/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

/-! # Rule-copy fibers over fixed binary parse skeletons -/

@[expose] public section
namespace RuleCopies
open Finset

/-- **A skeleton records a production type at every ordered node of a binary parse.**
Leaf and binary occurrences are distinguished by shape. The chosen input family of
skeletons can already impose all desired nonterminal, yield, and grammatical constraints.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, binary productions, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
specifies terminal and binary productions. Defined here. -/
inductive Tree (R : Type*) where
  | leaf (r : R) | fork (r : R) (l h : Tree R)
  deriving DecidableEq

/-- **An identity decoration independently chooses an available rule copy at every occurrence.**
A zero supply at an occurrence makes the fiber empty. Equal rule types may occur at many
nodes and their choices are separate.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, binary productions, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source supplies
the ordered binary parse model. Defined here. -/
def Decor {R : Type*} (m : R → Nat) : Tree R → Type
  | .leaf r => Fin (m r) | .fork r l h => Fin (m r) × Decor m l × Decor m h

/-- **The occurrence list records the root rule before the two child lists.**
It includes leaf rules, and a repeated rule contributes once per occurrence.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, binary productions, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text describes
rule occurrences in derivation trees. Defined here. -/
def rules {R : Type*} : Tree R → List R
  | .leaf r => [r] | .fork r l h => r::(rules l++rules h)

/-- **Forgetting rule identities has a product fiber with an exact one-copy deletion loss.**
For any distinguished rule the lost count is the product from other occurrences times
the difference of two powers at the distinguished occurrence count. If that rule is
absent or its supply is already zero, deletion does nothing. On a finite collection of
skeletons, the decorated count equals the number of supported skeletons exactly when
every occurrence in each supported skeleton has one available identity.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, binary productions, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source supplies
binary production structure. Proved here. -/
theorem deletion {R : Type*} [DecidableEq R] (m : R → Nat) (a : R) (S : Finset (Tree R)) :
    let minus := Function.update m a (m a-1)
    (∀ t,Nat.card (Decor m t)=((rules t).map m).prod) ∧
    (∀ t,Nat.card (Decor m t)-Nat.card (Decor minus t)=
      (((rules t).filter (· ≠ a)).map m).prod*
      ((m a)^((rules t).count a)-(m a-1)^((rules t).count a))) ∧
    ((∑ t ∈ S,Nat.card (Decor m t))=(S.filter (fun t => 0<Nat.card (Decor m t))).card ↔
      ∀ t ∈ S,0<Nat.card (Decor m t) → ∀ r ∈ rules t,m r=1) := by
  classical
  intro minus
  have card (w : R → Nat) (t : Tree R) : Nat.card (Decor w t)=((rules t).map w).prod := by
    induction t with
    | leaf r => simp [Decor,rules]
    | fork r l h il ih => simp [Decor,rules,Nat.card_prod,il,ih]
  have factor (xs : List R) (w : R → Nat) : (xs.map w).prod=
      ((xs.filter (· ≠ a)).map w).prod*(w a)^xs.count a := by
    induction xs with
    | nil => simp
    | cons r xs ih => by_cases e : r=a <;> simp_all [pow_succ] <;> ring
  have values (xs : List R) : ((xs.filter (· ≠ a)).map minus)=((xs.filter (· ≠ a)).map m) := by
    apply List.map_congr_left; intro r h; have ne := of_decide_eq_true (List.mem_filter.mp h).2
    simp [minus,ne]
  refine ⟨card m,?_,?_⟩
  · intro t; rw [card,card,factor (rules t) m,factor (rules t) minus,values,Nat.mul_sub]
    simp [minus]
  · let f := fun t => Nat.card (Decor m t)
    let g := fun t => if 0<f t then 1 else 0
    have cmp (t : Tree R) : g t≤f t := by dsimp [g]; split <;> omega
    have nod (xs : List R) : (xs.map m).prod=1 ↔ ∀ r ∈ xs,m r=1 := by
      induction xs with | nil => simp | cons r xs ih => simp [ih]
    have cg : (S.filter (fun t => 0<f t)).card=∑ t ∈ S,g t := by simp [g,Finset.sum_boole]
    change (∑ t ∈ S,f t)=(S.filter (fun t => 0<f t)).card ↔ _
    rw [cg,eq_comm,sum_eq_sum_iff_of_le (fun t _ => cmp t)]
    constructor
    · intro h t mem pos; apply (nod _).1; rw [←card]; have e := h t mem
      change 0<f t at pos; simp [g,pos] at e; exact e.symm
    · intro h t mem; by_cases pos : 0<f t
      · have e := (nod _).2 (h t mem pos); rw [←card] at e; simp [g,f,e]
      · simp [g,Nat.eq_zero_of_not_pos pos]

end RuleCopies
