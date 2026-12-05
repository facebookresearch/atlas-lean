/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.PEquiv
public import Mathlib.Data.Fintype.CardEmbedding
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.SetTheory.Cardinal.Finite

/-! # Counting partial one-to-one assignments
A partial bijection is an embedding from its set of matched applicants. Counting the fibers
gives the binomial-factorial formula without choosing a graph or imposing stability. -/

@[expose] public section
namespace MathlibExt.Combinatorics.PartialMatchingCount
open Finset

section Count

variable {α β : Type*} [Fintype α] [DecidableEq α]

/-- The matched applicants of a partial bijection. -/
def dom (μ : α ≃. β) : Finset α := univ.filter fun a => (μ a).isSome

omit [DecidableEq α] in
theorem isSome_of_mem_dom {μ : α ≃. β} {s : Finset α} (h : dom μ = s) {a : α} (ha : a ∈ s) :
    (μ a).isSome := by
  rw [← h] at ha
  simpa [dom] using ha

open Classical in
/-- The partial bijection that sends each `a ∈ s` to `f a` and leaves the rest unmatched. -/
noncomputable def ofEmbedding (s : Finset α) (f : s ↪ β) : α ≃. β where
  toFun a := if h : a ∈ s then some (f ⟨a, h⟩) else none
  invFun b := if h : ∃ a : s, f a = b then some h.choose.1 else none
  inv a b := by
    constructor
    · intro h
      split_ifs at h with hb
      obtain rfl := Option.some.inj h
      rw [dite_eq_left_of_eq_true (eq_true hb.choose.2)]
      exact congrArg some hb.choose_spec
    · intro h
      split_ifs at h with ha
      have hb : ∃ x : s, f x = b := ⟨⟨a, ha⟩, Option.some.inj h⟩
      rw [dite_eq_left_of_eq_true (eq_true hb)]
      exact congrArg some
        (congrArg Subtype.val (f.injective (hb.choose_spec.trans (Option.some.inj h).symm)))

theorem dom_ofEmbedding (s : Finset α) (f : s ↪ β) : dom (ofEmbedding s f) = s := by
  ext a
  by_cases ha : a ∈ s <;> simp [dom, ofEmbedding, ha]

/-- The embedding of the matched set given by a partial bijection. -/
noncomputable def toEmbedding {s : Finset α} (μ : {μ : α ≃. β // dom μ = s}) : s ↪ β where
  toFun a := (μ.1 a.1).get (isSome_of_mem_dom μ.2 a.2)
  inj' a b h := Subtype.ext (μ.1.inj (Option.get_mem (isSome_of_mem_dom μ.2 a.2)) (by
    have h' : (μ.1 a.1).get (isSome_of_mem_dom μ.2 a.2) =
        (μ.1 b.1).get (isSome_of_mem_dom μ.2 b.2) := h
    rw [h']
    exact Option.get_mem (isSome_of_mem_dom μ.2 b.2)))

/-- Partial bijections with matched set `s` are the embeddings of `s`. -/
noncomputable def fiberEquiv (s : Finset α) : {μ : α ≃. β // dom μ = s} ≃ (s ↪ β) where
  toFun := toEmbedding
  invFun f := ⟨ofEmbedding s f, dom_ofEmbedding s f⟩
  left_inv μ := by
    refine Subtype.ext (PEquiv.ext fun a => ?_)
    by_cases ha : a ∈ s
    · simp only [ofEmbedding, ha, dite_true, PEquiv.coe_mk]
      exact Option.some_get _
    · have : a ∉ dom μ.1 := by rw [μ.2]; exact ha
      simp only [dom, mem_filter, mem_univ, true_and, Option.not_isSome_iff_eq_none] at this
      simp [ofEmbedding, ha, this]
  right_inv f := Function.Embedding.ext fun a => by
    simp [toEmbedding, ofEmbedding]

variable [Fintype β]

omit [DecidableEq α] in
/-- The number of partial bijections between finite sets of sizes `a` and `b`
is `∑ k, C(a, k) · b (b-1) ⋯ (b-k+1)`: choose the `k` matched elements of `α`, then embed them. -/
theorem natCard_pequiv : Nat.card (α ≃. β) = ∑ k ∈ range (Fintype.card α + 1),
    (Fintype.card α).choose k * (Fintype.card β).descFactorial k := by
  classical
  have : ∀ s : Finset α, Finite {μ : α ≃. β // dom μ = s} :=
    fun s => Finite.of_equiv _ (fiberEquiv s).symm
  rw [← Nat.card_congr (Equiv.sigmaFiberEquiv (dom : (α ≃. β) → Finset α)), Nat.card_sigma]
  simp_rw [fun s => Nat.card_congr (fiberEquiv (β := β) s), Nat.card_eq_fintype_card,
    Fintype.card_embedding_eq, Fintype.card_coe]
  rw [← powerset_univ, sum_powerset_apply_card, card_univ]
  simp

/-- For `n` applicants and `n` one-seat programs, `n ≥ 0`:
`∑ k, C(n, k)² k!` feasible assignments. -/
theorem natCard_pequiv_fin (n : ℕ) :
    Nat.card (Fin n ≃. Fin n) = ∑ k ∈ range (n + 1), n.choose k ^ 2 * k.factorial := by
  rw [natCard_pequiv, Fintype.card_fin]
  refine sum_congr rfl fun k _ => ?_
  rw [Nat.descFactorial_eq_factorial_mul_choose]
  ring

/-- There are exactly seven partial bijections from a two-element set to a two-element set. -/
theorem natCard_pequiv_fin_two : Nat.card (Fin 2 ≃. Fin 2) = 7 := by
  rw [natCard_pequiv_fin]
  decide

end Count

end MathlibExt.Combinatorics.PartialMatchingCount
