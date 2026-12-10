/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Data.Set.Basic

/-! # Hennessy–Milner logic

A specification of the language, semantics, derived operators, and formula fragments.
-/

public section

namespace HennessyMilner

universe u v

/-- The free finitary syntax with truth, conjunction, negation, and labelled diamond. -/
inductive Formula (I : Type v) : Type v where
  | top
  | conj (left right : Formula I)
  | neg (body : Formula I)
  | diamond (label : I) (body : Formula I)

/-- The data and defining clauses of Hennessy–Milner logic over observation relations. -/
structure Logic (P : Type u) (I : Type v) (R : I → P → P → Prop) where
  satisfies : P → Formula I → Prop
  satisfies_top : ∀ p, satisfies p .top
  satisfies_conj : ∀ p A B, satisfies p (.conj A B) ↔ satisfies p A ∧ satisfies p B
  satisfies_neg : ∀ p A, satisfies p (.neg A) ↔ ¬ satisfies p A
  satisfies_diamond : ∀ p i A,
    satisfies p (.diamond i A) ↔ ∃ p', R i p p' ∧ satisfies p' A
  bottom : Formula I
  bottom_eq : bottom = .neg .top
  disj : Formula I → Formula I → Formula I
  disj_eq : ∀ A B, disj A B = .neg (.conj (.neg A) (.neg B))
  box : I → Formula I → Formula I
  box_eq : ∀ i A, box i A = .neg (.diamond i (.neg A))
  theory : P → Set (Formula I)
  theory_eq : ∀ p, theory p = {A | satisfies p A}
  equivalent : Set (Formula I) → P → P → Prop
  equivalent_iff : ∀ K p q, equivalent K p q ↔ ∀ A ∈ K, satisfies p A ↔ satisfies q A
  M : Set (Formula I)
  top_mem_M : Formula.top ∈ M
  conj_mem_M : ∀ A B, Formula.conj A B ∈ M ↔ A ∈ M ∧ B ∈ M
  neg_not_mem_M : ∀ A, Formula.neg A ∉ M
  diamond_mem_M : ∀ i A, Formula.diamond i A ∈ M ↔ A ∈ M
  N : Set (Formula I)
  N_subset_M : N ⊆ M
  top_mem_N : Formula.top ∈ N
  conj_not_mem_N : ∀ A B, Formula.conj A B ∉ N
  neg_not_mem_N : ∀ A, Formula.neg A ∉ N
  diamond_mem_N : ∀ i A, Formula.diamond i A ∈ N ↔ A ∈ N

/-- **Hennessy–Milner logic.** For arbitrary process and observation-label types and arbitrary
observation relations, construct satisfaction on the free finitary language `Formula I`, with
truth, conjunction, negation, and diamond interpreted by the clauses of `Logic`. Include the
abbreviations for falsity, disjunction, and box, the theory of each process, equivalence over
any formula set, the negation-free fragment `M`, and its conjunction-free subfragment `N`.

Source: M. Hennessy and R. Milner, "Algebraic laws for nondeterminism and concurrency",
Journal of the ACM 32(1):137–161 (1985), §2.2, "Logical characterization". -/
def_wanted hennessyMilnerLogic (P : Type u) (I : Type v) (R : I → P → P → Prop) :
    Logic P I R

end HennessyMilner
